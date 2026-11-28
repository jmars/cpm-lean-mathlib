/-
  Companion/Complex.lean — the scalar bridge, ℚ(i) → ℂ.

  The public lane computes over its own field `C`, a pair of `Rat`s: core Lean has
  no `Complex` and no `ring`, so every identity there is a manual proof over
  `Rat`. The companion computes over mathlib's `ℂ`, which has the order, the
  matrix library and the C⋆-algebra structure the two-way Choi–Kraus needs. This
  file is the entire interface between the two: the scalar map `toComplex`, its
  laws, and its entrywise lift `matToC : Mat α β → Matrix α β ℂ` together with
  the two facts that make the lift usable — `matToC_mcomp` for composition, and
  `sumL_eq_finset_sum` for the lane's list sums.

  THE LIFT IS NOT AN ISOMORPHISM. `C` is ℚ(i) and `ℂ` is much larger:
  `toComplex` is injective and never surjective. That asymmetry IS the unit's
  point — over ℚ(i) a PSD Choi matrix need not be a sum of Hermitian squares
  (`J = [[3]]`, and 3 is not a sum of two rational squares), while over ℂ it
  always is. So `toComplex_injective` is what lets the ℚ(i) obstruction stay a
  statement about `C` (the public lane's Python probe) while the ℂ side is proved
  here.

  Conventions. `Mat α β` is the public lane's `α → β → C` (rows `α`, columns `β`),
  so `toComplex` is applied entrywise with NO transpose: `matToC A a b` is the
  image of `A a b`. The `ᴴ` in `matToC_dagger` is mathlib's conjugate transpose,
  and on a SQUARE matrix `star` IS `ᴴ` (mathlib's `Star (Matrix n n α)` instance
  is `conjTranspose`) — which is why a Kraus operator, being rectangular
  `Matrix β α`, is daggered with `ᴴ` and not with `star` in `ChoiComplex.lean`.
-/
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Order
import Cpm.Choi

open scoped Matrix MatrixOrder ComplexOrder

namespace Companion

  /-- The scalar bridge: a public-lane `ℚ(i)` number (a pair of rationals) read as a
  mathlib complex number (a pair of reals). -/
  def toComplex (z : C) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩

  /-- The bridge is additive. -/
  theorem toComplex_add (z w : C) : toComplex (C.add z w) = toComplex z + toComplex w := by
    refine Complex.ext ?_ ?_ <;> simp [toComplex, C.add]

  /-- The bridge is multiplicative. -/
  theorem toComplex_mul (z w : C) : toComplex (C.mul z w) = toComplex z * toComplex w := by
    refine Complex.ext ?_ ?_ <;> simp [toComplex, C.mul]

  /-- The bridge takes the lane's conjugation (`re, -im`) to the star of `ℂ`. -/
  theorem toComplex_conj (z : C) : toComplex (C.conj z) = star (toComplex z) := by
    refine Complex.ext ?_ ?_ <;>
      simp [toComplex, C.conj, Complex.conj_re, Complex.conj_im]

  /-- The bridge takes zero to zero. -/
  theorem toComplex_zero : toComplex C.zero = 0 := by
    refine Complex.ext ?_ ?_ <;> simp [toComplex, C.zero]

  /-- The bridge takes one to one. -/
  theorem toComplex_one : toComplex C.one = 1 := by
    refine Complex.ext ?_ ?_ <;> simp [toComplex, C.one]

  /-- The bridge takes a rational scalar to the same rational scalar: the
  `ℚ(i) ⊂ ℂ` embedding the obstruction's witness travels along. -/
  theorem toComplex_ofRat (q : Rat) : toComplex (C.ofRat q) = (q : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [toComplex, C.ofRat]

  /-- The bridge is INJECTIVE: distinct ℚ(i) scalars stay distinct in ℂ. This is
  what transports a `C`-level statement (the ℚ(i) obstruction) into ℂ, and it is
  needed whenever a matrix identity over ℂ must be read back over ℚ(i). -/
  theorem toComplex_injective : Function.Injective toComplex := by
    intro z w h
    refine C.ext ?_ ?_
    · exact by simpa [toComplex] using congrArg Complex.re h
    · exact by simpa [toComplex] using congrArg Complex.im h

  /-- The entrywise lift of a public-lane matrix to a ℂ matrix. -/
  def matToC {α β : Type} (A : Mat α β) : Matrix α β ℂ := fun a b => toComplex (A a b)

  /-- The lift commutes with the dagger: `ᴴ` on ℂ is the lane's `dagger` read
  through `toComplex_conj`. -/
  theorem matToC_dagger {α β : Type} (A : Mat α β) : matToC (dagger A) = (matToC A)ᴴ := by
    ext a b
    simp [matToC, dagger, toComplex_conj]

  /-- The lift takes the lane's identity matrix to mathlib's. -/
  theorem matToC_matId {α : Type} [DecidableEq α] : matToC (matId α) = 1 := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [matToC, matId, toComplex_one]
    · simp [matToC, matId, h, toComplex_zero]

  /-- The lift is injective, entrywise from `toComplex_injective`. Needed to read a
  ℂ matrix identity back as a `C` matrix identity (`isTP_iff_mat`). -/
  theorem matToC_injective {α β : Type} : Function.Injective (matToC (α := α) (β := β)) := by
    intro A B h
    funext a b
    exact toComplex_injective (by simpa [matToC] using congrFun (congrFun h a) b)

  /-- The lane's `sumL` over a duplicate-free enumeration is the ℂ sum over the
  same entries. The `Nodup` hypothesis is the one that makes the `Finset` form
  legitimate; it is a hypothesis of the theorem, never hidden. -/
  theorem toComplex_sumL_toFinset {κ : Type} [DecidableEq κ] :
      ∀ (κs : List κ), κs.Nodup → ∀ (f : κ → C),
        toComplex (sumL (κs.map f)) = ∑ i ∈ κs.toFinset, toComplex (f i)
    | [], _, _ => by simp [sumL, toComplex_zero]
    | b :: bs, hnd, f => by
        have hb : b ∉ bs.toFinset := by
          simpa [List.mem_toFinset] using (List.nodup_cons.mp hnd).1
        rw [List.map_cons, sumL_cons, toComplex_add,
          toComplex_sumL_toFinset bs (List.nodup_cons.mp hnd).2 f,
          List.toFinset_cons, Finset.sum_insert hb]

  /-- **The ONE list↔sum lemma.** The public lane sums over an explicit
  enumeration list; mathlib sums over a `Finset`. This theorem is the single place
  they meet, and both hypotheses are EXPLICIT and both are used:

  * `hnd : κs.Nodup` — otherwise `κs.toFinset` collapses duplicates and the two
    sides disagree;
  * `hc : ∀ i, i ∈ κs` — otherwise the enumeration misses entries of `κ`.

  Dropping either restricts every theorem downstream to `List.finRange`-shaped
  bases, which is fine for the concrete `growBasis` of the public lane but wrong
  for an arbitrary basis — the trap this statement exists to avoid. -/
  theorem sumL_eq_finset_sum {κ : Type} [Fintype κ] [DecidableEq κ] (κs : List κ)
      (hnd : κs.Nodup) (hc : ∀ i, i ∈ κs) (f : κ → C) :
      toComplex (sumL (κs.map f)) = ∑ i, toComplex (f i) := by
    rw [toComplex_sumL_toFinset κs hnd f]
    have h : κs.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall (fun i => by simpa [List.mem_toFinset] using hc i)
    rw [h]

  /-- The lift commutes with composition, under the same explicit
  `Nodup`/`Complete` hypotheses as `sumL_eq_finset_sum` — the middle basis is what
  the lane's `mcomp` sums over. -/
  theorem matToC_mcomp {α β γ : Type} [Fintype β] [DecidableEq β] (βs : List β) (hnd : βs.Nodup)
      (hc : ∀ b, b ∈ βs) (A : Mat α β) (B : Mat β γ) :
      matToC (mcomp βs A B) = matToC A * matToC B := by
    ext a c
    simp only [matToC, mcomp, Matrix.mul_apply]
    rw [sumL_eq_finset_sum βs hnd hc (fun b => C.mul (A a b) (B b c))]
    exact Finset.sum_congr rfl (fun b _ => toComplex_mul (A a b) (B b c))

end Companion
