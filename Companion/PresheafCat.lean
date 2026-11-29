/-
  Companion/PresheafCat.lean — S0 of the QGDT denotation campaign: the public
  lane's hand-rolled presheaves on ω, read as mathlib functors into `CPM`.

  WHAT THIS FILE IS. `Presheaf` (cpm-lean/Cpm/Presheaf.lean:54) is DATA plus
  a LAW-as-predicate: a level family `obj n` with a basis enumeration, a
  restriction channel `res n m` at the Kraus-LIST grain (`res_tp` its trace
  preservation), and `IsPresheaf` the functoriality law. There is no `Functor`
  anywhere in the public lane — rule 7 forbids mathlib there — so the target
  shape `[ωᵒᵖ, CPM]` does not exist as a mathlib functor category until this
  file. `toFunctor` turns a `Presheaf` and its law into a `ℕᵒᵖ ⥤ CPM`;
  `ℕᵒᵖ` is the mathlib index: the public lane's `Cpm.Omega` is the same TYPE
  (`Nat`) but its `OmegaHom n m` is the Prop `n ≤ m`, so it is not a mathlib
  category and cannot be a `Functor`'s source — `ℕᵒᵖ` (preorder-as-category) is
  the same index in mathlib's vocabulary;
  `shiftAsFunctor` is `▷` on that functor category, precomposition with the
  successor; `toFunctor_shiftP` says the two agree on the public `shiftP`.

  THE GRAIN QUESTION (the campaign's correctness-critical surface). The public
  restriction is Kraus-list level (`res : (n m : Nat) → κ → Mat (obj n) (obj m)`)
  while the companion's `IsChannel` (Companion/CPMCat.lean:47) is ACTION level,
  an existential over a Kraus list at a given dimension pair. Two facts make the
  bridge go through without weakening anything:

  * `res_tp` is TOTAL in `n m`, so a restriction is a channel between ANY two
    levels, not only along an arrow of ω. That is why `toFunctor`'s `map` can
    ignore the arrow proof: the level pair already carries a channel, and the
    arrow only says where functoriality is DEMANDED.
  * `IsChannel`'s witness is CHOSEN here, not inherited: the Kraus list
    `k ↦ matConj e_p e_q (res p q k)` is exhibited, and the public `res_tp` is
    transported to it through the level bijections (`isTP_matConj`). No `Nodup`
    or completeness hypothesis is introduced anywhere inside the bridge itself.

  WHAT `Presheaf` DOES NOT CARRY — THE FINDING OF THIS UNIT. `CPM`'s arrows act
  on `Mat (Fin d) (Fin d)`, so a level's basis list must be an ENUMERATION of the
  level's type; `Presheaf` records it as a mere `List`, and `IsPresheaf` fixes it
  only as a summation index, so nothing in the record says the list covers the
  level. The bridge therefore takes
  `hnd : ∀ n, (P.basis n).Nodup` and `hc : ∀ n a, a ∈ P.basis n`. That is exactly
  the hypothesis pair the public lane's own `Cpm.idNT` / `Cpm.compNT`
  (Presheaf.lean:105, 113) already require on the natural-transformation layer,
  so it is the lane's established grain and not an invention of the companion.
  Both halves are load-bearing rather than cosmetic: without completeness there
  is no `Fin d` at all (no dimension), and without `Nodup` there is no bijection
  `obj n ≃ Fin d` to run the transport through — with a duplicated basis the
  diagonal restriction is not the identity ACTION on `Mat (Fin d) (Fin d)`, so
  `map_id` would be FALSE, not merely unproved.

  WHAT IS NOT HERE. No tensor/monoidal structure, no term table, no denotation
  of a derivation: those are S1/S2. This unit is the presheaf bridge only.
-/
import Companion.CPMCat
import Cpm.Shift
import Cpm.Tower
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

open CategoryTheory

namespace Companion

  /-! ## A level's basis, as a bijection onto `Fin d` -/

  /-- The dimension of level `n`: the length of its basis enumeration. -/
  def levelDim (P : Presheaf) (n : Nat) : Nat :=
    (P.basis n).length

  /-- **A level's basis read as a bijection `P.obj n ≃ Fin (levelDim P n)`.**
  `get` is injective because the basis has no duplicates (`hnd`) and surjective
  because it is complete (`hc`); `Equiv.ofBijective` supplies the inverse and,
  with it, the two round trips every proof below uses. This is the whole content
  of the added hypotheses: they buy the dimension. -/
  noncomputable def levelEquiv (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup)
      (hc : ∀ n a, a ∈ P.basis n) (n : Nat) : P.obj n ≃ Fin (levelDim P n) :=
    (Equiv.ofBijective (P.basis n).get
      ⟨fun i j hij => Fin.ext ((hnd n).getElem_inj.mp (by simpa using hij)),
       fun a => List.mem_iff_get.mp (hc n a)⟩).symm

  /-- On indices, the level equivalence IS the basis enumeration: `e.symm i` is
  the `i`-th element of the basis. -/
  theorem levelEquiv_symm_apply (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup)
      (hc : ∀ n a, a ∈ P.basis n) (n : Nat) (i : Fin (levelDim P n)) :
      (levelEquiv P hnd hc n).symm i = (P.basis n).get i := by
    simp only [levelEquiv]
    exact Equiv.symm_symm_apply _ i

  /-- The basis list IS the level equivalence's enumeration, in order:
  `(finRange d).map e.symm = basis`. This is the one list-shape fact the
  transport needs, and it is `List.ofFn_get` — no permutation argument. -/
  theorem levelEquiv_basis (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup)
      (hc : ∀ n a, a ∈ P.basis n) (n : Nat) :
      (List.finRange (levelDim P n)).map (levelEquiv P hnd hc n).symm = P.basis n := by
    have h : ((levelEquiv P hnd hc n).symm : Fin (levelDim P n) → P.obj n) = (P.basis n).get :=
      funext fun i => levelEquiv_symm_apply P hnd hc n i
    rw [h]
    show (List.finRange (P.basis n).length).map (P.basis n).get = P.basis n
    rw [← List.ofFn_eq_map, List.ofFn_get]

  /-- The same in the other direction: mapping the basis forward gives the
  canonical enumeration of `Fin d`. -/
  theorem basis_map_levelEquiv (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup)
      (hc : ∀ n a, a ∈ P.basis n) (n : Nat) :
      (P.basis n).map (levelEquiv P hnd hc n) = List.finRange (levelDim P n) := by
    conv_lhs => rw [← levelEquiv_basis P hnd hc n]
    simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply]
    exact List.map_id _

  /-! ## Reindexing a matrix along two level bijections

  `CPM`'s arrows act on `Mat (Fin d) (Fin d)`; the public lane's matrices are
  indexed by the level's own type. `matConj` is that transport. The lemmas below
  are its commutations with the public lane's `mcomp`, `dagger`, `msuml` and
  `chanApply`: a Kraus list carried along a level bijection is the carried
  channel, which is what lets `IsChannel` be discharged from `res_tp` instead of
  re-proved. -/

  /-- Reindex a matrix along two equivalences. -/
  def matConj {A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B') (X : Mat A B) : Mat A' B' :=
    fun a b => X (eA.symm a) (eB.symm b)

  /-- `matConj` applied twice, the second time undoing the first, is the
  identity. -/
  theorem matConj_matConj_symm {A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B')
      (Y : Mat A' B') :
      matConj eA eB (matConj eA.symm eB.symm Y) = Y := by
    funext a b
    simp only [matConj, Equiv.symm_symm, Equiv.apply_symm_apply]

  /-- The same with the order of the two transports reversed. -/
  theorem matConj_symm_matConj {A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B')
      (X : Mat A B) :
      matConj eA.symm eB.symm (matConj eA eB X) = X := by
    funext a b
    simp only [matConj, Equiv.symm_symm, Equiv.symm_apply_apply]

  /-- Composition of matrices is compatible with the transport — the middle sum
  moves along `eB` because `eB` is a bijection on the summation index. -/
  theorem mcomp_matConj {A A' B B' Γ Γ' : Type} (eA : A ≃ A') (eB : B ≃ B')
      (eΓ : Γ ≃ Γ') (βs : List B) (X : Mat A B) (Y : Mat B Γ) :
      mcomp (βs.map eB) (matConj eA eB X) (matConj eB eΓ Y)
        = matConj eA eΓ (mcomp βs X Y) := by
    funext a c
    simp only [mcomp, matConj, List.map_map, Function.comp_def]
    apply sumL_map_congr
    intro b _
    simp only [Equiv.symm_apply_apply]

  /-- `dagger` is the conjugate transpose, so it transports with the two sides
  swapped. -/
  theorem dagger_matConj {A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B') (X : Mat A B) :
      dagger (matConj eA eB X) = matConj eB eA (dagger X) := rfl

  /-- A matrix-level sum transports: `msuml` is entrywise, so the transport
  commutes with it definitionally. -/
  theorem msuml_matConj {κ A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B') (κs : List κ)
      (F : κ → Mat A B) :
      msuml (κs.map (fun k => matConj eA eB (F k))) = matConj eA eB (msuml (κs.map F)) := by
    funext a b
    simp only [msuml, matConj, List.map_map, Function.comp_def]

  /-- One Kraus map's sandwich transports: the composite steps are
  `mcomp_matConj` twice, with `dagger_matConj` to carry the adjoint. -/
  theorem kSandwich_matConj {A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B')
      (αs : List A) (K : Mat B A) (X : Mat A A) :
      kSandwich (αs.map eA) (matConj eB eA K) (matConj eA eA X)
        = matConj eB eB (kSandwich αs K X) := by
    simp only [kSandwich, dagger_matConj]
    rw [mcomp_matConj, mcomp_matConj]

  /-- **A channel transports along level bijections**: `chanApply` at the
  reindexed Kraus list is the reindexed `chanApply`. -/
  theorem chanApply_matConj {κ A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B')
      (αs : List A) (κs : List κ) (K : κ → Mat B A) (ρ : Mat A A) :
      chanApply (αs.map eA) κs (fun k => matConj eB eA (K k)) (matConj eA eA ρ)
        = matConj eB eB (chanApply αs κs K ρ) := by
    simp only [chanApply]
    rw [← msuml_matConj]
    simp only [kSandwich_matConj]

  /-- The trace-preservation sum transports the same way. -/
  theorem tpSum_matConj {κ A A' B B' : Type} (eA : A ≃ A') (eB : B ≃ B') (βs : List B)
      (κs : List κ) (K : κ → Mat B A) :
      tpSum (βs.map eB) κs (fun k => matConj eB eA (K k)) = matConj eA eA (tpSum βs κs K) := by
    funext a a'
    simp only [tpSum, matConj, List.map_map, Function.comp_def]
    apply sumL_map_congr
    intro k _
    apply sumL_map_congr
    intro b _
    simp only [Equiv.symm_apply_apply]

  /-- The identity matrix transports: `matId` is decided on indices, and a
  level bijection decides them the same way. -/
  theorem matConj_matId {A A' : Type} [DecidableEq A] [DecidableEq A'] (eA : A ≃ A') :
      matConj eA eA (matId A) = matId A' := by
    funext a a'
    simp only [matConj, matId]
    by_cases h : a = a'
    · subst h
      simp
    · have h' : eA.symm a ≠ eA.symm a' := fun he => h (eA.symm.injective he)
      simp [h, h']

  /-- **Trace preservation transports**: a TP Kraus list stays TP when its
  matrices are carried along level bijections and its target enumeration is
  carried with them. This is the step that keeps `IsChannel` honest at the action
  grain — the public `res_tp` is used, not assumed. -/
  theorem isTP_matConj {κ A A' B B' : Type} [decA : DecidableEq A] [decA' : DecidableEq A']
      (eA : A ≃ A') (eB : B ≃ B') (βs : List B) (κs : List κ) (K : κ → Mat B A)
      (h : IsTP βs κs K) :
      IsTP (βs.map eB) κs (fun k => matConj eB eA (K k)) := by
    unfold IsTP at h ⊢
    rw [tpSum_matConj, h, matConj_matId]

  /-! ## The bridge -/

  /-- The public lane's restriction `p ← q` read as an ACTION at the public
  grain. `res` takes no proof and `res_tp` is total, so this is defined for
  every pair of levels; the arrow of ω only says where the law is demanded. -/
  def levChan (P : Presheaf) (p q : Nat) :
      Mat (P.obj q) (P.obj q) → Mat (P.obj p) (P.obj p) :=
    chanApply (P.basis q) P.κs (P.res p q)

  /-- **THE BRIDGE: a `Presheaf` and its law ARE a mathlib functor into `CPM`.**
  Objects are the level dimensions, arrows are the restriction ACTIONS (channels
  by `res_tp`, which is total), and the two functor laws are exactly the two
  conjuncts of `IsPresheaf` read through the level bijections. Nothing else of
  the presheaf is used: no tensor, no naturality, no `NatTrans`.

  The arrow proof is ignored on purpose — a hom of `ℕᵒᵖ` is a proof of an
  inequality, and the restriction channel is indexed by the level PAIR. -/
  noncomputable def toFunctor (P : Presheaf) (h : IsPresheaf P)
      (hnd : ∀ n, (P.basis n).Nodup) (hc : ∀ n a, a ∈ P.basis n) : ℕᵒᵖ ⥤ CPM :=
    let e := levelEquiv P hnd hc
    { obj := fun n => ⟨levelDim P n.unop⟩
      map := fun {a b} _f =>
        { val := fun ρ => matConj (e b.unop) (e b.unop)
            (levChan P b.unop a.unop (matConj (e a.unop).symm (e a.unop).symm ρ))
          property := by
            refine ⟨P.κ, P.κs, fun k => matConj (e b.unop) (e a.unop)
              (P.res b.unop a.unop k), ?_, ?_⟩
            · intro ρ
              dsimp only [levChan]
              rw [← chanApply_matConj (e a.unop) (e b.unop) (P.basis a.unop) P.κs
                (P.res b.unop a.unop) (matConj (e a.unop).symm (e a.unop).symm ρ)]
              rw [matConj_matConj_symm, basis_map_levelEquiv]
            · have htp := isTP_matConj (decA := P.decEq a.unop) (eA := e a.unop)
                (eB := e b.unop) (P.basis b.unop) P.κs (P.res b.unop a.unop)
                (P.res_tp b.unop a.unop)
              rwa [basis_map_levelEquiv] at htp }
      map_id := fun a => by
        refine Subtype.ext (funext fun ρ => ?_)
        dsimp only [levChan]
        rw [h.1 a.unop (matConj (e a.unop).symm (e a.unop).symm ρ), matConj_matConj_symm]
        rfl
      map_comp := fun {a b c} h1 h2 => by
        refine Subtype.ext (funext fun ρ => ?_)
        show matConj (e c.unop) (e c.unop)
            (levChan P c.unop a.unop (matConj (e a.unop).symm (e a.unop).symm ρ))
          = matConj (e c.unop) (e c.unop)
              (levChan P c.unop b.unop (matConj (e b.unop).symm (e b.unop).symm
                (matConj (e b.unop) (e b.unop)
                  (levChan P b.unop a.unop (matConj (e a.unop).symm (e a.unop).symm ρ)))))
        dsimp only [levChan]
        rw [matConj_symm_matConj,
          ← h.2 c.unop b.unop a.unop (leOfHom (Quiver.Hom.unop h2))
            (leOfHom (Quiver.Hom.unop h1))
            (matConj (e a.unop).symm (e a.unop).symm ρ)] }

  /-! ## The shift, as a functor on the index and on the functor category -/

  /-- The successor on `ωᵒᵖ`, as a functor: level `n` becomes `n + 1` and an
  arrow `m ≤ n` becomes `m + 1 ≤ n + 1`. Both functor laws are
  `Subsingleton.elim` — a hom of ω IS a proof of a proposition. -/
  def omegaSucc : ℕᵒᵖ ⥤ ℕᵒᵖ where
    obj n := Opposite.op (n.unop + 1)
    map {_ _} f := (homOfLE (Nat.succ_le_succ (leOfHom (Quiver.Hom.unop f)))).op
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _

  /-- **`▷` on the functor category**: precomposition with the successor. This
  is the functor-category reading of the public lane's `shiftP`, which is
  precomposition on the index written out by hand. -/
  def shiftAsFunctor (F : ℕᵒᵖ ⥤ CPM) : ℕᵒᵖ ⥤ CPM :=
    omegaSucc ⋙ F

  /-- **`▷` is recovered levelwise**: the functor of the shifted presheaf at `n`
  is the functor of the presheaf one tick later — the companion's reading of the
  public lane's `(▷P).obj n = P.obj (n + 1)`. -/
  theorem toFunctor_shiftP_obj (P : Presheaf) (h : IsPresheaf P)
      (hnd : ∀ n, (P.basis n).Nodup) (hc : ∀ n a, a ∈ P.basis n) (n : ℕᵒᵖ) :
      (toFunctor (shiftP P) (shift_isPresheaf h) (fun m => hnd (m + 1))
          (fun m a => hc (m + 1) a)).obj n
        = (toFunctor P h hnd hc).obj (Opposite.op (n.unop + 1)) := by rfl

  /-- **The bridge commutes with the shift**: `shiftAsFunctor` is not a second
  construction. The functor of the shifted presheaf IS the shifted functor, so
  the public `▷` and the functor category's `▷` are the same operation. -/
  theorem toFunctor_shiftP (P : Presheaf) (h : IsPresheaf P)
      (hnd : ∀ n, (P.basis n).Nodup) (hc : ∀ n a, a ∈ P.basis n) :
      toFunctor (shiftP P) (shift_isPresheaf h) (fun m => hnd (m + 1))
          (fun m a => hc (m + 1) a)
        = shiftAsFunctor (toFunctor P h hnd hc) := by rfl

  /-! ## Non-vacuity: the lane's own concrete presheaf -/

  /-- **The bridge is inhabited by the lane's own data.** `Cpm.towerP` — the
  constant `Bool` family with the dephasing tick — becomes a functor into `CPM`
  through this bridge, with its own basis laws (`bitAs_nodup`,
  `bitAs_complete`) and its own presheaf law (`towerP_isPresheaf`). So `toFunctor`
  is not a construction that only a hypothetical presheaf could satisfy. -/
  noncomputable example : ℕᵒᵖ ⥤ CPM :=
    toFunctor towerP towerP_isPresheaf (fun _ => bitAs_nodup) (fun _ => bitAs_complete)

end Companion
