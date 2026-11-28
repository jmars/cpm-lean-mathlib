/-
  Companion/ChoiComplex.lean — the ℂ-native Choi/TP layer and the two-way
  Choi–PSD ⟺ Kraus theorem.

  The public lane (`Cpm/Choi.lean`) proves ONE direction over ℚ(i)
  (`kraus_choi_form`: a Kraus list's Choi matrix is a sum of Hermitian squares)
  and deliberately states no converse, because over ℚ(i) it is FALSE: the Choi
  matrix `J = [[3]]` has a non-negative quadratic form but is not `B†B`, since 3
  is not a sum of two rational squares. Over ℂ the converse is TRUE, and this
  file proves the two-way statement with the TP clause carried explicitly.

  WHERE THE TWO VOCABULARIES MEET. `choiMatrix`, `ptrace1Mat`, `IsTPMat` are the
  ℂ-native spellings of the public `choi`, `ptrace1`, `IsTP`. They are tied to
  the public lane by exactly four alignment theorems (`matToC_choi`,
  `matToC_ptrace1`, `matToC_tpSum`, `isTP_iff_mat`), and by nothing else: a lemma
  proved on one side is not silently cited on the other. The alignment section
  holds a fifth theorem, `ptrace1_choiMat`, which is ℂ-INTERNAL — it ties
  `ptrace1Mat` to `IsTPMat` without naming anything of the public lane.

  CONVENTION. The public lane's `choi` conjugates the SECOND factor
  (`C.conj (K i q.1 q.2)`) while its `tpSum`/`IsSumSq` conjugate the FIRST. The
  ℂ-native `choiMatrix` follows the `tpSum`/Kraus convention — star on the first
  factor — because that is the convention in which `ptrace1Mat (choiMatrix K)`
  is the TP matrix `Σᵢ Kᵢ†Kᵢ`, which is the whole point. The two conventions
  therefore differ by entrywise conjugation (the public lane's own
  `partial_trace` carries the same `conjMat` on its right-hand side), and
  `matToC_choi` states exactly that.

  A DAGGER CAVEAT. mathlib's `Star (Matrix n n α)` is `conjTranspose`, and it
  exists for SQUARE matrices only. A Kraus operator `K i : Matrix β α` is
  rectangular, so it is daggered with `ᴴ` (`Matrix.conjTranspose`), not `star`;
  a square `S : Matrix (β × α) (β × α)` is daggered with `star`, which IS `ᴴ`.
  Both readings are used below and the difference is grammatical, not
  mathematical.
-/
import Mathlib.Analysis.Matrix.Order
import Companion.Complex

open scoped MatrixOrder ComplexOrder Matrix

namespace Companion

  /-- The ℂ Choi matrix of a finite Kraus family `K : κ → Matrix β α ℂ`, on the
  index `β × α` (output factor first, input factor second). Written out rather
  than as a Kronecker product because a row/column index of `β × α` on both sides
  is not what `kron` produces.

  Entrywise conjugation is on the FIRST factor: this is the convention in which
  `ptrace1Mat` returns the TP matrix `Σᵢ Kᵢ†Kᵢ` (see `ptrace1_choiMat`), and it is
  the transpose of the public lane's `choi`, which conjugates the second. -/
  def choiMatrix {κ α β : Type} [Fintype κ] (K : κ → Matrix β α ℂ) :
      Matrix (β × α) (β × α) ℂ :=
    fun p q => ∑ i, star (K i p.1 p.2) * K i q.1 q.2

  /-- Trace out the FIRST component of a product index — the output factor `γ` of
  a Choi matrix on `γ × α`. The ℂ-native spelling of the public `ptrace1`. -/
  def ptrace1Mat {γ α : Type} [Fintype γ] (A : Matrix (γ × α) (γ × α) ℂ) :
      Matrix α α ℂ :=
    fun a a' => ∑ c, A (c, a) (c, a')

  /-- Trace preservation, ℂ-native: the Kraus family's dagger-products are the
  identity on the SOURCE index. The dagger is `ᴴ`, not `star`: the Kraus
  operators are rectangular `Matrix β α` and only square matrices carry mathlib's
  `Star` instance (which is `conjTranspose`). -/
  def IsTPMat {κ α β : Type} [Fintype κ] [Fintype α] [DecidableEq α] [Fintype β]
      (K : κ → Matrix β α ℂ) : Prop :=
    ∑ i, (K i)ᴴ * K i = 1

  /-! ## Alignment with the public lane

  The five theorems below are the only place the ℂ vocabulary and the public
  lane's vocabulary meet: the four alignment theorems of the header
  (`matToC_choi`, `matToC_ptrace1`, `matToC_tpSum`, `isTP_iff_mat`) and the
  ℂ-internal `ptrace1_choiMat`. Each alignment carries its `Nodup`/`Complete`
  hypotheses explicitly, because the public lane sums over a list and mathlib
  sums over a `Finset`. -/

  /-- The public `choi` read through the bridge is the ℂ Choi matrix, entrywise
  conjugated: the public lane conjugates the second factor, `choiMatrix` the
  first. (The public lane's own `partial_trace` carries the same `conjMat` on its
  right-hand side, for the same reason.) -/
  theorem matToC_choi {κ α β : Type} [Fintype κ] [DecidableEq κ] (κs : List κ) (hnd : κs.Nodup)
      (hc : ∀ i, i ∈ κs) (K : κ → Mat β α) :
      matToC (choi κs K) = (choiMatrix (fun i => matToC (K i))).map star := by
    ext p q
    simp only [matToC, choi, choiMatrix, Matrix.map_apply, star_sum]
    rw [sumL_eq_finset_sum κs hnd hc
      (fun i => C.mul (K i p.1 p.2) (C.conj (K i q.1 q.2)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [toComplex_mul, toComplex_conj, star_mul, star_star]
    exact mul_comm _ _

  /-- The public `ptrace1` read through the bridge is the ℂ partial trace — here
  the two spellings agree exactly, unlike `choi`. -/
  theorem matToC_ptrace1 {γ α : Type} [Fintype γ] [DecidableEq γ] (γs : List γ) (hnd : γs.Nodup)
      (hc : ∀ c, c ∈ γs) (A : Mat (γ × α) (γ × α)) :
      matToC (ptrace1 γs A) = ptrace1Mat (matToC A) := by
    ext a a'
    simp only [matToC, ptrace1, ptrace1Mat]
    rw [sumL_eq_finset_sum γs hnd hc (fun c => A (c, a) (c, a'))]

  /-- The public `tpSum` read through the bridge is the ℂ TP matrix. This is the
  matrix-level form of `isTP_iff_mat`, and it is what makes the TP condition
  transfer in both directions. -/
  theorem matToC_tpSum {κ α β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]
      (βs : List β)
      (hnd : βs.Nodup) (hc : ∀ b, b ∈ βs) (κs : List κ) (hndκ : κs.Nodup)
      (hcκ : ∀ i, i ∈ κs) (K : κ → Mat β α) :
      matToC (tpSum βs κs K) = ∑ i, (matToC (K i))ᴴ * matToC (K i) := by
    ext a a'
    simp only [matToC, tpSum, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [sumL_eq_finset_sum κs hndκ hcκ
      (fun i => sumL (βs.map (fun b => C.mul (C.conj (K i b a)) (K i b a'))))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sumL_eq_finset_sum βs hnd hc (fun b => C.mul (C.conj (K i b a)) (K i b a'))]
    exact Finset.sum_congr rfl (fun b _ => by rw [toComplex_mul, toComplex_conj])

  /-- **TP transfers both ways**: the public lane's `IsTP` on a list of `C`
  matrices holds iff the ℂ-native `IsTPMat` holds on the bridged family. The
  backward direction is where `matToC_injective` is used. -/
  theorem isTP_iff_mat {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α]
      [DecidableEq κ] [DecidableEq β]
      (βs : List β) (hnd : βs.Nodup) (hc : ∀ b, b ∈ βs) (κs : List κ)
      (hndκ : κs.Nodup) (hcκ : ∀ i, i ∈ κs) (K : κ → Mat β α) :
      IsTP βs κs K ↔ IsTPMat (fun i => matToC (K i)) := by
    constructor
    · intro h
      simp only [IsTPMat]
      rw [← matToC_tpSum βs hnd hc κs hndκ hcκ K, h, matToC_matId]
    · intro h
      apply matToC_injective
      rw [matToC_tpSum βs hnd hc κs hndκ hcκ K, h, matToC_matId]

  /-- **The TP transfer through the Choi matrix**: taking the output-partial trace
  of the Choi matrix gives the TP matrix. This is the ℂ form of the public
  `trace_preserving_iff`'s content, and it is the step that carries the hypothesis
  `ptrace1Mat J = 1` into the Kraus form of `psd_choi_kraus_ℂ`. -/
  theorem ptrace1_choiMat {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
      (K : κ → Matrix β α ℂ) :
      ptrace1Mat (choiMatrix K) = ∑ i, (K i)ᴴ * K i := by
    ext a a'
    simp only [ptrace1Mat, choiMatrix, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    exact Finset.sum_comm

  /-! ## The two directions

  `kraus_choi_psd_ℂ` is the easy one and holds over any ℚ(i)-in-ℂ: a sum of
  Hermitian squares has a non-negative quadratic form. `psd_choi_kraus_ℂ` is the
  one that fails over ℚ(i) and needs ℂ's square roots — that is the unit's real
  content. -/

  /-- **Kraus ⟹ Choi is PSD** (⟸ of the two-way theorem). Each `vecMulVec (star a) a`
  is PSD, and a finite sum of PSD matrices is PSD; over ℂ the cone of the
  `StarOrderedRing` is exactly the sums of Hermitian squares. -/
  theorem kraus_choi_psd_ℂ {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
      (K : κ → Matrix β α ℂ) : (choiMatrix K).PosSemidef := by
    have h : choiMatrix K
        = ∑ i, Matrix.vecMulVec (star (fun p : β × α => K i p.1 p.2))
            (fun p : β × α => K i p.1 p.2) := by
      ext p q
      simp [choiMatrix, Matrix.vecMulVec, Matrix.sum_apply]
    rw [h]
    exact Matrix.posSemidef_sum Finset.univ
      (fun i _ => Matrix.posSemidef_vecMulVec_star_self _)

  /-- **Splitting a square matrix's rows into Kraus operators.** A square
  `S` on `β × α` is a family of Kraus operators `K (i, c, a'') : Matrix β α` —
  one per ROW `(c, a'')` of `S` — and the Choi matrix of that family is `S†S`.
  This is the reshape `psd_choi_kraus_ℂ` performs, isolated so that the headline
  statement reads as the two facts it is. -/
  theorem choiMatrix_reshape {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
      (S : κ → Matrix (β × α) (β × α) ℂ) :
      choiMatrix (fun j : κ × β × α => fun b a => S j.1 (j.2.1, j.2.2) (b, a))
        = ∑ i, star (S i) * S i := by
    ext p q
    simp only [choiMatrix, Matrix.sum_apply, Matrix.mul_apply, Matrix.star_apply]
    rw [Fintype.sum_prod_type]

  /-- **Choi PSD + TP ⟹ a Kraus form** (⟹ of the two-way theorem, the direction
  that is FALSE over ℚ(i)).

  `J`'s non-negativity in the `StarOrderedRing` of matrices is `J = Σᵢ star Sᵢ * Sᵢ`
  for square `Sᵢ` (`StarOrderedRing.le_iff` + `AddSubmonoid.closure_induction`),
  and splitting each `Sᵢ` into its rows gives Kraus operators whose Choi matrix is
  `Σᵢ Sᵢ†Sᵢ = J` (`choiMatrix_reshape`). The TP clause `ptrace1Mat J = 1` is USED,
  not assumed away: it is what turns the same sum into `IsTPMat K`, via
  `ptrace1_choiMat`. Dropping it makes the statement false — `J = 2 • 1` on
  `Fin 1 × Fin 1` is PSD with no TP Kraus form, which is the probe
  `notes/probes/falsify-choi-complex.lean` records. -/
  theorem psd_choi_kraus_ℂ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
      (J : Matrix (β × α) (β × α) ℂ) (hJ : J.PosSemidef) (htp : ptrace1Mat J = 1) :
      ∃ (κ : Type) (_ : Fintype κ) (K : κ → Matrix β α ℂ), choiMatrix K = J ∧ IsTPMat K := by
    have hle : (0 : Matrix (β × α) (β × α) ℂ) ≤ J := hJ.nonneg
    obtain ⟨p, hp, hJp⟩ := (StarOrderedRing.le_iff 0 J).mp hle
    rw [zero_add] at hJp
    have key : ∃ (κ : Type) (_ : Fintype κ) (S : κ → Matrix (β × α) (β × α) ℂ),
        ∑ i, star (S i) * S i = p := by
      refine AddSubmonoid.closure_induction
        (motive := fun x _ => ∃ (κ : Type) (_ : Fintype κ)
          (S : κ → Matrix (β × α) (β × α) ℂ), ∑ i, star (S i) * S i = x) ?_ ?_ ?_ hp
      · rintro x ⟨s, rfl⟩
        exact ⟨PUnit, inferInstance, fun _ => s, by simp⟩
      · exact ⟨Empty, inferInstance, fun e => e.elim, by simp⟩
      · rintro x y _ _ ⟨κ₁, _, S₁, hS₁⟩ ⟨κ₂, _, S₂, hS₂⟩
        refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim S₁ S₂, ?_⟩
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, hS₁, hS₂]
    obtain ⟨κ, _, S, hS⟩ := key
    let K : κ × β × α → Matrix β α ℂ := fun j b a => S j.1 (j.2.1, j.2.2) (b, a)
    refine ⟨κ × β × α, inferInstance, K, ?_, ?_⟩
    · rw [choiMatrix_reshape S, hS, ← hJp]
    · have h1 : ptrace1Mat (choiMatrix K) = 1 := by
        rw [choiMatrix_reshape S, hS, ← hJp, htp]
      have h2 := ptrace1_choiMat K
      rw [h1] at h2
      exact h2.symm

  /-- **The two-way theorem**: a matrix on `β × α` is the Choi matrix of a TP Kraus
  family iff it is PSD and its output-partial trace is the identity. Both
  directions, over ℂ — the statement the public lane cannot make over ℚ(i), and
  the reason this lane exists. -/
  theorem choi_psd_iff_kraus_ℂ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
      (J : Matrix (β × α) (β × α) ℂ) :
      (∃ (κ : Type) (_ : Fintype κ) (K : κ → Matrix β α ℂ), choiMatrix K = J ∧ IsTPMat K)
        ↔ J.PosSemidef ∧ ptrace1Mat J = 1 := by
    constructor
    · rintro ⟨κ, _, K, rfl, hK⟩
      exact ⟨kraus_choi_psd_ℂ K, by rw [ptrace1_choiMat]; exact hK⟩
    · rintro ⟨hJ, htp⟩
      exact psd_choi_kraus_ℂ J hJ htp

  /-! ## The witness pair

  `J₃ = 3 • 1` on `Fin 1 × Fin 1`. Over ℂ it is PSD (and by the two-way theorem it
  has a TP Kraus form); over ℚ(i) it is NOT a sum of Hermitian squares, because
  `3 = x² + y²` has no rational solution. The companion proves only the ℂ side:
  the ℚ(i) side is the public lane's MEASURED Python probe
  `cpm-lean/notes/probes/falsify-choi.py`, and re-proving it in Lean is not this
  unit's business (it would need a rational two-squares theorem). -/

  /-- `J₃`, the public lane's obstruction witness, as a public-lane matrix. -/
  def J3 : Mat (Fin 1 × Fin 1) (Fin 1 × Fin 1) := fun _ _ => ⟨3, 0⟩

  /-- **The ℂ side of the gap**: `J₃` bridged into ℂ is positive semidefinite, even
  though over ℚ(i) it is not a sum of Hermitian squares (the public probe). This
  statement and the probe are the two halves of the unit's exhibit. -/
  theorem J3_psd_ℂ : (matToC J3).PosSemidef := by
    have hd : matToC J3 = Matrix.diagonal (fun _ : Fin 1 × Fin 1 => (3 : ℂ)) := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      rw [hab]
      simp only [J3, matToC, toComplex, Matrix.diagonal_apply_eq]
      exact Complex.ext (by norm_num) (by norm_num)
    rw [hd]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun _ => Complex.nonneg_iff.mpr ⟨by simp, by simp⟩)

end Companion
