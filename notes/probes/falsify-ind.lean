/-
  notes/probes/falsify-ind.lean — the falsifiers of the ind-object unit. Run
  standalone by the companion gate (rule 8):

    lake env lean notes/probes/falsify-ind.lean

  Each block pins one way the unit can be wrong, so that a weakening turns this
  file red rather than passing silently.

  (a) THE UNIVERSAL PROPERTY IS NON-VACUOUS. `growInd_universal` says every
      cocone on the chain has a unique factor from `growInd`. A universal
      property that only degenerate cocones satisfy proves nothing, so the
      falsifier is the canonical cocone: its unique factor is the IDENTITY. If
      the statement were changed to something a non-identity endomorphism also
      satisfies, this block stops proving what it claims.
  (b) NO FINITE LEVEL IS THE UNION. Every level has dimension `n+1`
      (`growFun_obj`) and the levels are unbounded, so the union is not among
      them — U3's `grow_unbounded`, restated. This is the honest negative; the
      NON-REPRESENTABILITY of `growInd` (`growInd_not_representable` below) is
      NAMED and NOT proved: it needs a dimension invariant for channels, which
      this lane does not have (plan open question 4).
  (c) THE FUNCTOR IS THE PUBLIC CHAIN, NOT A COPY. `growFun_map_apply` holds by
      `rfl`: the functor's arrow IS `Cpm.growRes`'s channel. A copy of the chain
      would satisfy the same statements with a proof; the `rfl` is what makes
      the ind-object an ind-object OF THE CHAIN (anti-fiat).
-/
import Companion.Ind

open CategoryTheory

namespace Companion.Falsify

  /-- (a) At the canonical cocone the unique factor is the identity — the
  universal property is not vacuous. -/
  theorem canonical_factor_is_identity :
      (growInd_universal growCocone).choose = 𝟙 growInd :=
    growInd_canonical

  /-- (a) ... and that factor is a factor: it commutes with every leg, so "the
  unique factor is the identity" is a statement about a factor that exists. -/
  theorem canonical_factor_commutes (k : ℕ) :
      growLeg k ≫ (growInd_universal growCocone).choose = growCocone.ι.app k :=
    (growInd_universal growCocone).choose_spec.1 k

  /-- (b) No finite level is the union: level `n` has dimension `n+1`. -/
  theorem no_finite_level_is_the_union (n : ℕ) : (growFun.obj n).dim = n + 1 :=
    growFun_obj n

  /-- (b) ... and the levels are unbounded, so "the largest level" does not
  exist to be the union. -/
  theorem levels_are_unbounded (N : ℕ) : ∃ n : ℕ, N < (growFun.obj n).dim :=
    ⟨N, by rw [growFun_obj]; omega⟩

  /-- (b) NAMED, not proved: `growInd` is (would be) a level's Yoneda image. The
  `Nonempty` is because `Ind CPM`'s morphisms live behind `ShrinkHoms`, so an
  isomorphism there is not data this file can name a witness of. -/
  def growInd_representable : Prop :=
    ∃ X : CPM, Nonempty (growInd ≅ (Ind.yoneda (C := CPM)).obj X)

  /-- (b) NAMED, not proved — the honest residue of this unit. Proving it needs
  a dimension invariant for channels (a CP map does not raise the rank of a PSD
  matrix), which needs `Field Cpm.C`'s inverse and `Matrix.rank` over ℚ(i); it is
  plan open question 4, not this unit's content. -/
  def growInd_not_representable : Prop := ¬ growInd_representable

  /-- (c) The functor's arrow IS the public lane's channel, by `rfl`. -/
  theorem functor_arrow_is_the_public_channel {n m : ℕ} (h : n ⟶ m)
      (ρ : Mat (Fin (n + 1)) (Fin (n + 1))) :
      (growFun.map h).val ρ = chanApply (growBasis n) [()] (fun _ => growRes m n) ρ :=
    growFun_map_apply h ρ

end Companion.Falsify
