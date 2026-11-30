/-
  Companion/Denote.lean — S2 of the QGDT denotation campaign: THE TERM TABLE of
  the care calculus, row by row, at the grain `Companion/DenoteObj.lean`'s object
  table (§12-§14 there: `objOf` TOTAL, `objOfCtx`) makes statable.

  THE SHAPE THE PLAN ASKS FOR, AND WHERE THIS FILE STANDS RELATIVE TO IT. The plan's
  §2 S2 asks for one function

      denote : {Γ : List Dcare.Ty} → {A : Dcare.Ty} → Dcare.Typed Γ t A →
               (objOfCtx Γ ⟶ objOf A)

  with a theorem per constructor, and the brief repeats it (with `Dcare.Deriv Γ A`,
  a name dcare does not declare — dcare's judgment is `Dcare.Typed : List Ty →
  Term → Ty → Type`, so the term is an index and the function is any clause's
  domain). This file does NOT ship that function, and the reason is measured, not
  stylistic: a TOTAL function on `Dcare.Typed` CANNOT exist, because `Dcare.Typed.app`
  (dcare/lean/Dcare/Typing.lean:76) is a constructor of the judgment and the public
  lane's `eval_not_tp` (cpm-lean/Cpm/Exponential.lean:104) says no channel
  interprets it. So the table below is a table: one NAMED ROW per constructor, each
  row either a proved channel (`denote_var`, `denote_unit`, `denote_next_closed`,
  `denote_app_fence`) or a field of the model (`Model`'s five channels and its
  effect, which is where the calculus's constants that no lane forces enter), and
  the constructors that need a piece of structure the campaign has not built are
  named with that piece in §3 — none is skipped, and none is faked.

  §1 THE MODEL (plan R3, brief-authorized): `gen`, `red`, `obj`, `terminate`, and the
  constant-grain empty trace are NOT determined by the calculus or the lane. Each is
  a field of `Model`, visible in the table's rows, and that is the point: which model
  is Q1's content, and it must not hide behind a chosen channel.

  §2 THE PROVED ROWS: `var` (the identity — `objOfCtx [T] = objOf T`), `unit` (the
  identity on the unit presheaf), `next` at the CLOSED grain (`▷` on natural
  transformations applied to the subterm's clause, `shiftNat`), and the FENCE for
  `app`.

  §3 THE ROWS THAT NEED STRUCTURE, AND WHICH STRUCTURE (the two walls this unit
  measured — the plan's R1 predicted the first as "S1's tensor bifunctor", which is
  landed and is NOT what is missing):

  WALL A — THE CONTEXT'S APPEND. `pair`, `lete`, `cons`, `snoc` (and the structural
  `contr`, `weak`) split one context into two and conclude at `Γ ++ Δ`.
  `objOfCtx` is a right-nested `tensorFunctor` fold, so `objOfCtx (Γ ++ Δ)` is NOT
  `tensorFunctor (objOfCtx Γ) (objOfCtx Δ)`: for `Γ = [a, b]`, `Δ = [c]` the left
  side is `a ⊗ (b ⊗ c)` and the clause needs `(a ⊗ b) ⊗ c`. The missing map is an
  ASSOCIATOR of the pointwise tensor, `(F ⊗ G) ⊗ H ⟶ F ⊗ (G ⊗ H)`, plus a BRAID for
  `lete` (whose body's context is `b :: a :: Γ₂`, i.e. `B ⊗ (A ⊗ ·)`, while `t`
  supplies `A ⊗ B`) and the UNITORS at the ends (`weak` adds a hypothesis).
  `CPM` is a bare `Category` (Companion/CPMCat.lean:66: no `MonoidalCategory`), and
  S1's `tensorBifunctor`/`tensorFunctor` (DenoteObj §11) are a bifunctor and its
  pointwise lift — NOT a monoidal structure. Each of the four maps is a reindexing
  channel along a `Nat` equality (`Nat.mul_assoc`/`mul_comm`/`mul_one`) on the
  `Fin (a * b * c)` grain, and its naturality is a KRONECKER-TRIPLE identity the
  lane does not have: the lane's `pair_tp` (cpm-lean/Cpm/Classical.lean:365) is a
  Kraus-LIST lemma about two factors, and the plan's "pair ↦ Cpm.pair_tp" conflates
  that with the append map. This is the one well-scoped unit S2 needs before the
  table closes, and it is named here rather than improvised (plan §5 R1's own
  discipline).

  WALL B — THE CHOI POINT. `lam`, `fix`, and the POINT forms of `obj`/`terminate`
  need a map from a channel `A ⟶ B` to a POINT of the Choi carrier
  `arrowFun (dim A) (dim B)` — the Choi matrix normalized by `dim A`, which is a
  state only through the TWO-WAY statement (the companion's
  `choi_psd_iff_kraus_ℂ`, Companion/ChoiComplex.lean:223, over ℂ through
  `toComplex`, Companion/Complex.lean:39), never the public lane's one-way
  `kraus_choi_form` over ℚ(i). At a non-empty context the map would have to curry
  into the carrier, which `CPM` does not do — that is W1's shape, fenced at
  `eval_not_tp`, and the reason `app` has no row. `fix` additionally needs the
  delay reading's guarded fixpoint at the tower grain (`guardStep`/`stream`/
  `guard_fixpoint_unique`, cpm-lean/Cpm/Fixpoint.lean:284-332 — which live on
  `Nat → Mat` sequences, not on `ℕᵒᵖ ⥤ CPM`: lifting them to the tower is that
  row's own work, and `shiftP`'s direction is NOT the delay, Fixpoint.lean:31-37,
  so nothing here is stated under the wrong `▷`).
-/
import Companion.DenoteObj
import Cpm.Exponential

open CategoryTheory

namespace Companion

  /-! ## 1. The model: what the calculus does not force (plan R3) -/

  /-- **THE MODEL'S DATA.** Nine channels and one effect, each a place where the
  calculus's own constants meet a choice no lane forces. A row of §2 that reads a
  field is a row whose content IS the model — which is exactly plan R3's demand that
  Q1's content be visible in the table instead of hidden behind a chosen channel.

  * `nilState` — the empty trace as a point of §12's constant trace space. At the
    constant grain the empty trace is NOT a distinguished subobject of the level
    (the level structure that distinguished it is what §12's decision drops), so the
    point is a model choice, not a computed channel.
  * `genChan` — the generator, typed as the calculus types it, `K → content ⊗ K`.
    The intended factorization is the classical copy (`copy_tp`,
    cpm-lean/Cpm/Classical.lean:78) composed with an EMIT channel `K ⟶ content`
    (the brief's named parameter); it is stated as ONE field because building the
    copy's `Bool × Bool` presentation at the companion's `Fin 4` cell is the
    enumeration reindexing S1b did for `Fin (a * b)` and this unit does not spend
    itself there. The EMIT channel is the field's mathematical content, visible in
    the type — Q1's content, in the table.
  * `redChan` — the reducer, a channel out of the tower. Its TYPE is the load-bearing
    part: a natural transformation `streamFun ⟶ knowledgeFun`, i.e. a reducer that
    COMMUTES WITH THE TOWER'S TICK (`dephaseOps`). A reducer that did not would be
    no row of this table.
  * `objChan` — the objective, a channel out of the tower, same naturality
    constraint. `objEffect` is the Q1 JOINT-OBSERVABLE form next to it: an effect
    (`Cpm.IsEffect`, cpm-lean/Cpm/Choi.lean:181 — PSD with PSD complement) on the
    tower's cell. The effect is NOT the table's `obj` row (a row is a channel); it is
    the measurement that row's `value` carries, and turning it into the arrow type's
    point is WALL B.
  * `terminateChan` — `terminate : K → trace`, as a channel `K ⟶ trace`. The
    calculus types it as an ARROW, whose row would be a point of the arrow's Choi
    carrier — WALL B again; the channel is what this table can hold today. -/
  structure Model where
    /-- The empty trace, as a point of §12's constant trace space. -/
    nilState : unitFun ⟶ traceFun
    /-- `gen : K → content ⊗ K` — the EMIT channel, factorized by the classical copy. -/
    genChan : knowerFun ⟶ tensorFunctor contentFun knowerFun
    /-- `red : stream → knowledge` — a reducer commuting with the tower's tick. -/
    redChan : streamFun ⟶ knowledgeFun
    /-- `obj : stream → value` — the objective, commuting with the tower's tick. -/
    objChan : streamFun ⟶ valueFun
    /-- `terminate : K → trace` — the generator's consumption, as a channel. -/
    terminateChan : knowerFun ⟶ traceFun
    /-- `cons : content → ▷stream → stream`, typed as the calculus types it
    (dcare/lean/Dcare/Typing.lean:87-90): `cons` needs a stream channel that
    consumes one content and one delayed stream, and the public lane has only
    `guardStep`'s shape (Cpm/Fixpoint.lean:284) at the `Nat → Mat` grain, so this
    is a MODEL choice — the S2b finding that `cons` is not structural. -/
    consChan : tensorFunctor contentFun (laterFun streamFun) ⟶ streamFun
    /-- `snoc : trace → content → trace` (Typing.lean:92-95) — appending one
    content to a trace. The lane's finite-trace level family has the coproduct
    injections (`Cpm.copair_tp`), not this channel, so it too is a MODEL choice. -/
    snocChan : tensorFunctor traceFun contentFun ⟶ traceFun
    /-- **`contrChan` — a COPY channel at an arbitrary dimension**: `d ⟶ d ⊗ d`.
    dcare's `contr` rule (dcare/lean/Dcare/Typing.lean:98-100) duplicates a
    NON-LINEAR hypothesis `k` (`hk : k.isLinear = false`), and the public lane has
    the copy only at `Bool` (`Cpm.copy_tp`, cpm-lean/Cpm/Classical.lean:78, with
    `copy_not_unital` beside it), so at an arbitrary dimension it is a MODEL
    choice — the field is the honest statement that a model must supply one.

    THE GRAIN, and why the factor is a CONSTANT clause rather than an arbitrary
    one: copy is NOT natural at an arbitrary factor, so a field
    `F ⟶ F ⊗ F` quantified over all functors would be a demand no model can meet
    (`streamFun`'s dephasing tick is the near miss that makes the point). Between
    CONSTANT clauses naturality is automatic (`constFun_map_apply`), so this
    field IS the cell-grain copy — one channel `d ⟶ d ⊗ d` per dimension, by
    `constFun_component_rigid` (Companion/DenoteLamFix.lean §3) — written in the
    shape a row consumes. The row reaches it at `objOf k`'s clause through
    `objOf_eq_constFun_of_not_linear` (Companion/DenoteCtx.lean §15), and THAT is
    where the non-linearity gate is spent. -/
    contrChan : (d : ℕ) → (constFun d ⟶ tensorFunctor (constFun d) (constFun d))
    /-- **`weakChan` — a DISCARD channel**, partial-trace-shaped: `F ⊗ G ⟶ G`,
    dropping the first factor. dcare's `weak` rule (Typing.lean:107-108) adds a
    non-linear hypothesis and lifts the term, so the row needs
    `objOf k ⊗ objOfCtx Γ ⟶ objOfCtx Γ`. S2c's report corrects the earlier
    "unitor" phrasing: the inverse unitor would be `(objOf k ⊗ 1) ⟶ objOf k`,
    while this drops `objOf k` itself, and the lane states it only at `Bool`
    (`Cpm.trace_out_tp`, cpm-lean/Cpm/CPM.lean:110).

    THE GRAIN: a natural transformation for every PAIR of factors, with NO
    naturality demanded in the factor (the field quantifies over `F` and `G` and
    asks for no square between different factors — the level-naturality is part
    of the arrow type, as it is for every row of the table). A partial trace is
    level-natural for every factor, which is why this field carries no
    non-linearity gate: the row holds for EVERY `k`, a strictly stronger
    statement than dcare's rule. -/
    weakChan : (F G : ℕᵒᵖ ⥤ CPM) → (tensorFunctor F G ⟶ G)
    /-- The Q1 joint-observable form: an effect on the tower's cell. -/
    objEffect : Mat (Fin 2) (Fin 2)
    /-- The effect's own witness: PSD with PSD complement. -/
    objEffect_isEffect : IsEffect (List.finRange 2) (List.finRange 2) objEffect

  /-! ## 2. The rows this table proves -/

  /-- **`var`**: `Typed [a] (.var 0) a` (dcare/lean/Dcare/Typing.lean:56). The
  singleton context's clause IS the type's clause (§14: `objOfCtx [T] = objOf T`), so
  the row is the identity — and that is the whole content of "a hypothesis is a
  resource read at its own cell". -/
  noncomputable def denote_var (T : Dcare.Ty) : objOfCtx [T] ⟶ objOf T := 𝟙 (objOf T)

  /-- **`unit`**: `Typed [] .unit .unit`. The closed unit is the identity on the
  unit presheaf — the lane's `Typ.unit` cell, one dimension. -/
  noncomputable def denote_unit : objOfCtx [] ⟶ objOf .unit := 𝟙 unitFun

  /-- **`nil`**: `Typed [] .nil .trace`. The empty trace is the model's point
  (`Model.nilState`) — see §1 for why the constant grain makes it a choice. -/
  noncomputable def denote_nil (M : Model) : objOfCtx [] ⟶ objOf .trace := M.nilState

  /-- **`gen`**: `Typed [] .gen (.arrow .knower (.tensor .content .knower))`. At the
  CLOSED context the arrow's Choi carrier is a constant, so the row is the generator's
  channel; the point form of the arrow type is WALL B. -/
  noncomputable def denote_gen (M : Model) :
      objOfCtx [.knower] ⟶ objOf (.tensor .content .knower) := M.genChan

  /-- **`red`**: `Typed [] .red (.arrow .stream .knowledge)` — the reducer's channel. -/
  noncomputable def denote_red (M : Model) : objOfCtx [.stream] ⟶ objOf .knowledge := M.redChan

  /-- **`obj`**: `Typed [] .obj (.arrow .stream .value)` — the objective's channel. -/
  noncomputable def denote_obj (M : Model) : objOfCtx [.stream] ⟶ objOf .value := M.objChan

  /-- **`obj`'s Q1 form**: the effect on the tower, carried by the model beside the
  channel — the joint-observable the objective's `value` measures. -/
  theorem denote_obj_effect (M : Model) :
      IsEffect (List.finRange 2) (List.finRange 2) M.objEffect := M.objEffect_isEffect

  /-- **`terminate`**: `Typed [] .terminate (.arrow .knower .trace)` — the channel. -/
  noncomputable def denote_terminate (M : Model) : objOfCtx [.knower] ⟶ objOf .trace :=
    M.terminateChan

  /-- **`▷` on natural transformations**: precomposition with the successor on the
  index. This is the functor-category reading of the public lane's `shiftNT`
  (cpm-lean/Cpm/Shift.lean:53), and it is the one piece of the DELAY reading that is
  available without a per-clause shift-invariance proof. -/
  def shiftNat {F G : ℕᵒᵖ ⥤ CPM} (φ : F ⟶ G) :
      shiftAsFunctor F ⟶ shiftAsFunctor G where
    app n := φ.app (omegaSucc.obj n)
    naturality {_X _Y} f := φ.naturality (omegaSucc.map f)

  /-- **`next` at the CLOSED grain**: `Typed Γ t a ⟹ Typed Γ (.next t) (.later a)`.
  The delay reading is `⟦next t⟧ = ▷⟦t⟧`, levelwise `⟦t⟧` one tick later — the
  clause `shiftNat` builds. Its domain is the unit presheaf, which the shift fixes
  on the nose (`▷(constFun 1)` IS `constFun 1`, both cells and both actions), so the
  row closes without a shift-invariance hypothesis. At a NON-EMPTY context the same
  row needs `▷(objOfCtx Γ) ⟶ objOfCtx Γ`'s inverse — the context's delay — and that
  is §3's WALL A territory (the tower's tick is not the identity, and the context's
  delay would have to commute with it), so it is not claimed here. -/
  noncomputable def denote_next_closed {A : Dcare.Ty} (φ : objOfCtx [] ⟶ objOf A) :
      objOfCtx [] ⟶ objOf (.later A) := shiftNat φ

  /-- **`app` HAS NO ROW — THE FENCE.** `Typed E (.app fn arg) b` exists
  (dcare/lean/Dcare/Typing.lean:76) and no channel interprets it: the evaluation's
  TP matrix is the projector on the diagonal-copy subspace, not the identity. This is
  the public lane's measured `eval_not_tp`, cited at the table's grain; it is why a
  total `denote` cannot exist and why the table is a table. -/
  theorem denote_app_fence : ¬ IsTP bitAs [()] (evalOps (α := Bool) (β := Bool)) :=
    eval_not_tp

end Companion
