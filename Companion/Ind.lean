/-
  Companion/Ind.lean — the union of the growing chain, as an OBJECT.

  THE QUESTION THIS FILE ANSWERS. U3's chain (`Companion/CPMCat.lean`'s
  `growFun : ℕ ⥤ CPM`) has levels of dimension `n+1` and restriction channels
  between them, but "the union of all the levels" is not a level: no finite
  dimension is the union (`Cpm.grow_unbounded`, restated in
  `notes/probes/falsify-ind.lean`). What `Ind CPM` supplies is a CATEGORY in
  which the union exists — the ind-completion, whose objects are filtered
  colimits of representables. So `growInd` below is not a new mathematical
  object built by hand; it is mathlib's `Ind.lim` applied to `growFun`, and the
  universal property is the colimit's.

  WHAT IS PROVED. (1) `growInd` is the colimit of the chain's Yoneda image, so
  the level embeddings `growLeg k` exist and the cocone they form is the
  canonical one; (2) `growInd_universal` — any cocone on the chain has exactly
  one factor from `growInd`, i.e. the object has the ind-object universal
  property; (3) `growInd_isIndObject` — its presheaf presentation IS an
  ind-object, so it really lives in `Ind CPM` rather than merely being named
  there; (4) `growInd_canonical` — at the canonical cocone the unique factor is
  the IDENTITY, which is what makes (2) non-vacuous (a universal property
  satisfied only by degenerate cocones would prove nothing).

  WHAT IS NOT PROVED, AND WHY. `growInd` is NOT shown to be non-representable
  (that the union is not a finite-dimensional object). That needs a dimension
  invariant for channels — a CP map does not raise the rank of a PSD matrix,
  which needs `Field Cpm.C`'s inverse, `Matrix.rank` over ℚ(i), and a
  left-inverse lemma (plan open question 4, ~200–400 lines). The honest residue
  proved here is the level dimension `(growFun.obj n).dim = n+1`, nothing more.

  THE DIMENSION-ONLY SPIKE (measured here, not assumed). The tempting refutation
  is "a representable colimit would force one finite dim with `dim = n+1` for
  every `n`", and it does NOT go through: representability would give, for each
  level `n`, an arrow `growFun.obj n ⟶ X` in CPM — a CHANNEL, and channels exist
  from any dimension into a fixed one (the trace into `⟨1⟩` is one, and it is a
  legitimate cocone leg because every restriction is TP), so no inequality on
  `dim X` follows. The obstruction has to be carried by the CHANNELS
  (rank/monotonicity), which is why the residue is Q4 rather than a `dim`
  argument. What the object dimension CAN say is the honest half landed below:
  the functor's own levels are unbounded, so the union is not `growFun.obj n`
  for any single `n`.
-/
import Companion.CPMCat

namespace Companion

  open CategoryTheory Limits

  /-- **THE IND-OBJECT**: the union of the growing chain. Mathlib's `Ind.lim` is
  `colim` after the Yoneda embedding (`Ind.lim I = whiskeringRight ⋙ colim`), so
  this is exactly "the filtered colimit of the levels, taken in `Ind CPM`". The
  object is `noncomputable` because `Ind.lim` chooses a colimit. -/
  noncomputable def growInd : Ind CPM := (Ind.lim (C := CPM) ℕ).obj growFun

  /-- `growInd` IS the colimit of the chain's Yoneda image — the identification
  that lets the universal property below be the colimit's own. The two sides are
  definitionally equal (`Ind.lim`'s object part is `colim.obj`), so the witness
  is the identity isomorphism, not a construction. -/
  noncomputable def growInd_colimit :
      colimit (growFun ⋙ Ind.yoneda) ≅ growInd :=
    Iso.refl _

  /-- The leg of level `k`: that level's Yoneda image sits in the union. -/
  noncomputable def growLeg (k : ℕ) :
      (growFun ⋙ Ind.yoneda).obj k ⟶ growInd :=
    colimit.ι (growFun ⋙ Ind.yoneda) k ≫ growInd_colimit.hom

  /-- The canonical cocone: the union, with its own legs. -/
  noncomputable def growCocone : Cocone (growFun ⋙ Ind.yoneda) where
    pt := growInd
    ι :=
      { app := fun k => growLeg k
        naturality := fun {a b} h => by
          have hw := colimit.w (F := growFun ⋙ Ind.yoneda) h
          show (growFun ⋙ Ind.yoneda).map h ≫ growLeg b = growLeg a ≫ 𝟙 growInd
          rw [Category.comp_id, growLeg, growLeg, ← Category.assoc, hw] }

  /-- **THE UNIVERSAL PROPERTY OF THE UNION.** Every cocone on the chain has
  exactly one factor `growInd ⟶ c.pt` commuting with all the legs. The `∃!` is
  between two ARROWS (a candidate and the colimit's desc), not an object with
  itself: uniqueness is what makes the union an ind-limit rather than a mere
  cocone point. -/
  theorem growInd_universal (c : Cocone (growFun ⋙ Ind.yoneda)) :
      ∃! h : growInd ⟶ c.pt, ∀ k, growLeg k ≫ h = c.ι.app k := by
    refine ⟨growInd_colimit.inv ≫ (colimit.isColimit (growFun ⋙ Ind.yoneda)).desc c,
      fun k => ?_, fun y hy => ?_⟩
    · rw [growLeg, Category.assoc, Iso.hom_inv_id_assoc]
      exact (colimit.isColimit (growFun ⋙ Ind.yoneda)).fac c k
    · have hdesc : growInd_colimit.hom ≫ y =
          (colimit.isColimit (growFun ⋙ Ind.yoneda)).desc c := by
        refine (colimit.isColimit (growFun ⋙ Ind.yoneda)).uniq c _ (fun k => ?_)
        rw [← Category.assoc]
        exact hy k
      calc y = (growInd_colimit.inv ≫ growInd_colimit.hom) ≫ y := by
              rw [Iso.inv_hom_id, Category.id_comp]
        _ = growInd_colimit.inv ≫ (growInd_colimit.hom ≫ y) := Category.assoc _ _ _
        _ = growInd_colimit.inv ≫ (colimit.isColimit (growFun ⋙ Ind.yoneda)).desc c := by
              rw [hdesc]

  /-- **THE UNION IS AN IND-OBJECT**, not merely an object of `Ind CPM` by
  naming: the presheaf presenting it satisfies `IsIndObject`. -/
  theorem growInd_isIndObject : IsIndObject ((Ind.inclusion CPM).obj growInd) :=
    growInd.isIndObject_inclusion_obj

  /-- **THE UNIVERSAL PROPERTY IS NON-VACUOUS.** At the canonical cocone the
  unique factor is the identity: the union's own legs determine `growInd`, so
  `growInd_universal` is not a statement about cocones that only degenerate ones
  satisfy. -/
  theorem growInd_canonical :
      (growInd_universal growCocone).choose = 𝟙 growInd :=
    ((growInd_universal growCocone).choose_spec.2 (𝟙 growInd)
      (fun k => Category.comp_id (growLeg k))).symm

  /-- **THE DIMENSION-ONLY HALF OF THE NON-REPRESENTABILITY QUESTION — and its
  boundary.** The functor's own levels are UNBOUNDED: no single natural number
  bounds `(growFun.obj n).dim`, so the union is not `growFun.obj n` for any one
  `n`. This is what the object dimension CAN prove, and it is all it can: a
  representable presentation would constrain the CHANNELS (each level has a
  channel into `X` whatever `X.dim` is), not the dimensions, so the
  non-representability residue is `Cpm`'s rank invariant, not this. Stated as a
  negation so it cannot be read as representability itself. -/
  theorem growFun_dims_unbounded :
      ¬ ∃ d : ℕ, ∀ n : ℕ, (growFun.obj n).dim ≤ d := by
    rintro ⟨d, hd⟩
    have h := hd (d + 1)
    rw [growFun_obj] at h
    omega

end Companion
