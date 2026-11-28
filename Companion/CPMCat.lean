/-
  Companion/CPMCat.lean — CPM as a category, and U3's growing chain as a functor
  into it.

  WHY THIS FILE EXISTS. The public lane proves that trace-preserving maps
  compose (`Cpm.tp_comp`) and that a channel's action is its Kraus list's
  (`Cpm.cpm_comp`), but it never states the two as a CATEGORY: there is no
  `Category` instance on anything, so there is nowhere for a colimit to live.
  This file supplies exactly that — cells are finite dimensions, arrows are
  channels (a SUBTYPE of the matrix maps, so being a channel is carried, not
  assumed) — and then reads `Cpm.Graded`'s growing chain as a functor
  `ℕ ⥤ CPM`, which is what makes the chain's union an object of `Ind CPM`
  (`Companion/Ind.lean`).

  WHAT IS DELIBERATELY NOT HERE. No product/cartesian-closure structure (W1 is
  refuted at `Bool ⊕ Bool`), no ℂ-native category, no dimension invariant for
  channels. The only content is the category, the functor, and the three
  same-chain theorems below.

  `obj n = ⟨n+1⟩` IS `Cpm.growObj n = Fin (n+1)`: the functor's arrow is the
  public lane's `growRes` channel, not a re-proof of it (`growFun_map_apply` is
  `rfl`). A functor built from a COPY of the chain would satisfy the same
  theorems with the same statements and prove nothing about the chain.
-/
import Mathlib.CategoryTheory.Limits.Indization.Category
import Cpm.Graded

open CategoryTheory

namespace Companion

  /-- A cell: its dimension, as a STRUCTURE and not an abbreviation for `ℕ`.
  The distinction is load-bearing: `CPM := ℕ` would make `IsFiltered CPM` fail
  to synthesize (mathlib's filteredness for a preorder is stated for the
  preorder itself, and the `ℕ`-valued `Hom` of a functor's *target* must be the
  target's own hom), and the arrows below index matrices by `Fin dim`, which an
  abbreviation would silently rewrite to `Fin ·` of a bare numeral. -/
  structure CPM where
    /-- The dimension of the cell. -/
    dim : ℕ

  /-- A map of density matrices between two cells is a CHANNEL when it IS a
  Kraus list's action, trace-preserving at the target. This is the proposition
  the subtype below carries: `Cpm.chanApply` is the action and `Cpm.IsTP` the
  trace condition, so being CP is used (the map is exhibited as an action)
  rather than assumed. -/
  def IsChannel (m n : CPM)
      (f : Mat (Fin m.dim) (Fin m.dim) → Mat (Fin n.dim) (Fin n.dim)) : Prop :=
    ∃ (κ : Type) (κs : List κ) (K : κ → Mat (Fin n.dim) (Fin m.dim)),
      (∀ ρ, f ρ = chanApply (List.finRange m.dim) κs K ρ)
        ∧ IsTP (List.finRange n.dim) κs K

  /-- The arrows: channels `m ⟶ n`, as a subtype. Everything below reads an
  arrow's action as `.val` and its channel property as `.property`, so no
  theorem about channels has to be reproved for the category. -/
  def Channel (m n : CPM) : Type :=
    { f : Mat (Fin m.dim) (Fin m.dim) → Mat (Fin n.dim) (Fin n.dim) // IsChannel m n f }

  /-- **CPM is a category**: dimensions are the objects, channels the arrows.
  Identity from `id_channel`/`chanApply_idOps`, composition from the public
  lane's `cpm_comp` (the composite ACTS as the two actions in turn) and
  `tp_comp` (trace preservation is closed under composition) — the two theorems
  that make a Kraus list a channel rather than a set of lists. Universe
  `.{0,0}`: `κ : Type` in `IsChannel` keeps every hom in `Type 0`, which is what
  `Ind CPM` needs to be a `Type 1` category. -/
  instance : Category.{0,0} CPM where
    Hom m n := Channel m n
    id m :=
      ⟨fun ρ => ρ,
        ⟨Unit, [()], idOps (Fin m.dim),
          fun ρ => (chanApply_idOps (List.finRange m.dim) (List.nodup_finRange m.dim)
            (fun a => List.mem_finRange a) ρ).symm,
          id_channel (List.finRange m.dim) (List.nodup_finRange m.dim)
            (fun a => List.mem_finRange a)⟩⟩
    comp {m n k} f g :=
      ⟨fun ρ => g.val (f.val ρ), by
        obtain ⟨κf, κsf, Kf, hf, hf_tp⟩ := Subtype.property f
        obtain ⟨κg, κsg, Kg, hg, hg_tp⟩ := Subtype.property g
        refine ⟨κf × κg, kronElems κsf κsg, compOps (List.finRange n.dim) Kf Kg,
          fun ρ => ?_, ?_⟩
        · show g.val (f.val ρ)
              = chanApply (List.finRange m.dim) (kronElems κsf κsg)
                  (compOps (List.finRange n.dim) Kf Kg) ρ
          rw [hf ρ, hg (chanApply (List.finRange m.dim) κsf Kf ρ)]
          exact (cpm_comp (List.finRange m.dim) (List.finRange n.dim)
            (List.finRange k.dim) κsf κsg Kf Kg ρ).symm
        · exact tp_comp (List.finRange m.dim) (List.finRange n.dim) (List.finRange k.dim)
            κsf κsg Kf Kg (List.nodup_finRange n.dim) (fun b => List.mem_finRange b)
            hf_tp hg_tp⟩
    id_comp f := Subtype.ext (funext fun ρ => rfl)
    comp_id f := Subtype.ext (funext fun ρ => rfl)
    assoc f g h := Subtype.ext (funext fun ρ => rfl)

  /-- The composition's ACTION is the two actions in turn — `rfl`, because the
  composite's value was DEFINED as the composite function. Stated so that no
  later proof has to unfold the `Category` instance. -/
  theorem channel_comp_apply {m n k : CPM} (f : m ⟶ n) (g : n ⟶ k)
      (ρ : Mat (Fin m.dim) (Fin m.dim)) :
      (f ≫ g).val ρ = g.val (f.val ρ) := rfl

  /-- Every arrow IS a channel — the subtype's own property, named so that a
  proof can cite the connection between the category and `Cpm`'s vocabulary
  instead of re-deriving it. -/
  theorem channel_isChannel {m n : CPM} (f : Channel m n) : IsChannel m n f.val :=
    f.property

  /-- **U3's growing chain, as a functor into CPM**: level `n` is dimension
  `n+1`, and the arrow `n ⟶ m` (i.e. `n ≤ m`) is the restriction channel
  `Cpm.growRes m n`, trace-preserving on the arrow region by
  `Cpm.growRes_tp`. The diagonal is `Cpm.growRes_self_action` and the
  composition law is `Cpm.growRes_action` — the public lane's chain laws, cited,
  not re-proved. -/
  def growFun : ℕ ⥤ CPM where
    obj n := ⟨n + 1⟩
    map {a b} h :=
      ⟨fun ρ => chanApply (growBasis a) [()] (fun _ => growRes b a) ρ,
        ⟨Unit, [()], fun _ => growRes b a, fun _ => rfl, growRes_tp b a h.le⟩⟩
    map_id a := Subtype.ext (funext fun ρ => growRes_self_action a ρ)
    map_comp {a b c} h1 h2 :=
      Subtype.ext (funext fun ρ => growRes_action c b a h1.le h2.le ρ)

  /-! ## The same-chain theorems

  Three `rfl`-level statements that pin the functor to U3's chain. They are the
  anti-fiat clause of this unit: if `growFun` were built from its own copy of the
  restrictions, `growFun_map_apply` would need a proof, and the ind-object of
  `Companion/Ind.lean` would be the ind-object of a copy. -/

  /-- The object at level `n` has dimension `n+1` — `Cpm.growObj`'s level. -/
  theorem growFun_obj (n : ℕ) : (growFun.obj n).dim = n + 1 := rfl

  /-- **The functor's arrow IS `growRes`**: on states, `growFun.map h` is
  `Cpm.chanApply (Cpm.growBasis n) [()] (fun _ => Cpm.growRes m n)` — the public
  lane's channel, definitionally. -/
  theorem growFun_map_apply {n m : ℕ} (h : n ⟶ m) (ρ : Mat (Fin (n + 1)) (Fin (n + 1))) :
      (growFun.map h).val ρ = chanApply (growBasis n) [()] (fun _ => growRes m n) ρ := rfl

  /-- The functor's arrow is TRACE-PRESERVING by the public lane's `growRes_tp`
  — the hypothesis `m ≤ n` is `h.le`, not decoration (`Cpm.growContra_not_tp`). -/
  theorem growFun_map_tp {n m : ℕ} (h : n ⟶ m) :
      IsTP (growBasis m) [()] (fun _ => growRes m n) :=
    growRes_tp m n h.le

end Companion
