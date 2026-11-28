/-
  notes/probes/falsify-choi-complex.lean — the falsifiers of the ℂ Choi–Kraus
  unit. Run standalone by the companion gate (rule 8):

    lake env lean notes/probes/falsify-choi-complex.lean

  Each block pins one way the two-way theorem can be got wrong, and proves the
  NEGATIVE so that a weakening turns this file red rather than passing silently.

  (a) THE TP CLAUSE IS LOAD-BEARING. `psd_choi_kraus_ℂ` must USE `ptrace1Mat J =
      1`. `J = 2 • 1` on `Fin 1 × Fin 1` is PSD (so the PSD hypothesis alone is
      satisfiable) and has NO TP Kraus form: every family whose Choi matrix is
      `2 • 1` fails the TP condition. Drop `htp` and the theorem is then false.
  (b) `choiMatrix` IS NOT INJECTIVE IN `K`. One and the same Choi matrix has two
      different Kraus presentations (`[1, 1]` and `[1, -1]` on `Bool`), so the
      two-way theorem is about EXISTENCE of a Kraus family, never uniqueness.
  (c) THE ℂ-vs-ℚ(i) GAP. `J₃ = 3 • 1` is PSD over ℂ (the companion proves it)
      while over ℚ(i) it is not a sum of Hermitian squares, because 3 is not a
      sum of two rational squares. The ℚ(i) half is MEASURED by the public
      lane's Python probe `cpm-lean/notes/probes/falsify-choi.py`; the companion
      only NAMES that statement here and does not re-prove it in Lean.
-/
import Companion.ChoiComplex

open scoped MatrixOrder ComplexOrder Matrix

namespace Companion.Falsify

/-- (a) The weakened hypothesis is satisfiable: `2 • 1` on `Fin 1 × Fin 1` is
positive semidefinite, so a PSD-only converse would claim it has a TP Kraus
form. -/
theorem two_smul_one_psd :
    ((2 : ℂ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)).PosSemidef := by
  have h : ((2 : ℂ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ))
      = Matrix.diagonal (fun _ : Fin 1 × Fin 1 => (2 : ℂ)) := by
    ext a b
    have hab : a = b := Subsingleton.elim a b
    rw [hab]
    simp [Matrix.diagonal]
  rw [h]
  exact Matrix.posSemidef_diagonal_iff.mpr (fun _ => Complex.nonneg_iff.mpr ⟨by simp, by simp⟩)

/-- (a) ... and it has NO TP Kraus form. This is the `¬`-statement the weakened
⟹ would contradict; the proof is the calculation `ptrace1Mat (2 • 1) = 2 • 1`
against the TP identity. -/
theorem no_tp_kraus_for_two :
    ¬ ∃ (κ : Type) (_ : Fintype κ) (K : κ → Matrix (Fin 1) (Fin 1) ℂ),
      choiMatrix K = (2 : ℂ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
        ∧ IsTPMat K := by
  rintro ⟨κ, _, K, hJ, hTP⟩
  -- The TP condition forces the partial trace of the Choi matrix to be `1`...
  have h : ptrace1Mat ((2 : ℂ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)) = 1 := by
    rw [← hJ, ptrace1_choiMat K]
    simpa only [IsTPMat] using hTP
  -- ... whose `(0, 0)` entry is `2`, not `1`.
  have hentry := congrFun (congrFun h 0) 0
  simp [ptrace1Mat] at hentry

/-- (b) Two Kraus families with the same Choi matrix: `K₁ = [1, 1]` and
`K₂ = [1, -1]` on `Bool`. So `choiMatrix` is not injective, and the two-way
theorem can only be about existence. -/
theorem kraus_presentation_not_unique :
    ∃ K₁ K₂ : Bool → Matrix (Fin 1) (Fin 1) ℂ,
      K₁ ≠ K₂ ∧ choiMatrix K₁ = choiMatrix K₂ := by
  refine ⟨fun _ _ _ => 1, fun b _ _ => if b then 1 else (-1 : ℂ), ?_, ?_⟩
  · intro h
    have h1 := congrFun (congrFun (congrFun h false) 0) 0
    norm_num at h1
  · ext p q
    simp [choiMatrix, Fintype.univ_bool]
    norm_num

/-- (c) The ℂ half of the gap: `J₃` bridged into ℂ is PSD (the companion's
`J3_psd_ℂ`, restated here so the probe stands on its own). -/
theorem j3_psd_complex : (matToC J3).PosSemidef := J3_psd_ℂ

/-- (c) The ℚ(i) half, NAMED and not re-proved: "`J₃` is not a sum of Hermitian
squares over ℚ(i)" is MEASURED false by the public lane's Python probe
`cpm-lean/notes/probes/falsify-choi.py` (3 is not a sum of two rational
squares). Proving it in Lean would need the rational two-squares theorem, which
is not this unit's content — so it is a `def` naming the proposition, never an
unproved theorem. -/
def J3_not_isSumSq_over_Q : Prop := ¬ IsSumSq [()] J3

end Companion.Falsify
