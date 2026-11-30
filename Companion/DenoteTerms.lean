/-
  Companion/DenoteTerms.lean — S8 of the QGDT denotation campaign: TERM ELABORATION.

  WHAT THIS FILE IS. The campaign's rows (`Companion/Denote.lean` §2, `DenoteCtx` §12
  §14 §15, `DenoteLamFix` §5) are channels, one per constructor of dcare's judgment
  `Dcare.Typed : List Ty → Term → Ty → Type` (dcare/lean/Dcare/Typing.lean:53). S2,
  S5, S6 and S7 each recorded the same gap: NO dcare `Typed` term had ever been
  elaborated against those rows — the rows' types were checked against Typing.lean by
  hand. This file closes that gap with a machine: `denote?`, a function on dcare's OWN
  judgment (no mirror type, no re-declared calculus) that walks a derivation and
  returns the composite of the table's rows, and `none` exactly where the table has
  no row at the derivation's grain.

  WHY AN `Option`. A TOTAL function `Dcare.Typed Γ t A → (objOfCtx Γ ⟶ objOf A)`
  CANNOT exist: `Dcare.Typed.app` is a constructor of the judgment
  (Typing.lean:57-59) and the public lane's `eval_not_tp` (cpm-lean/Cpm/Exponential.lean:104)
  refutes every channel interpretation of it — that is `denote_app_fence`, the
  table's own fence. So `denote?` is honest in its TYPE: `none` means "this
  derivation's constructor has no row at this grain", and every `none` is proved
  below (§4), never assumed.

  §3 THE CENSUS, constructor by constructor. `COVERED` = the elaborator reaches the
  table's row and the result is a channel:
    var, unit, nil                       — the closed rows (`denote_var`/`_unit`/`_nil`)
    gen, red, obj, terminate             — the CONSTANT rows, through the Choi POINT
                                           (`denote_lam`): the table's rows for these
                                           constants are the arrow's uncurried channel
                                           (`denote_gen` …), and a point of the arrow's
                                           clause needs `lamPoint`; `arrowRowOf` is that
                                           map and §2 records it as the one place the
                                           realizer reads the level-0 component
    pair, lete, cons, snoc               — the context-split rows (Wall A's append)
    contr, weak                          — the structural rows (S5's model fields)
    next, lam at the EMPTY context       — the delay row and the Choi row, both of
                                           which the table states only at `[]`
  `EXCLUDED` = `none`, with the measured reason:
    app                                  — the fence (`eval_not_tp`): W1 in Lean
    fix                                  — `denote_fix` needs a `FixRow d` (S2d/S7),
                                           which `Model` does not carry; the row
                                           exists but the model the table quantifies
                                           over does not supply its datum
    next, lam at a NON-EMPTY context     — measured confinement (Denote.lean:185-192,
                                           DenoteLaws §1): the delay of a context that
                                           is not shift-fixed, and the cell reading of
                                           a body whose clause is not level-uniform at
                                           a context, are not rows the table has.

  THE MODEL'S FIELDS ARE PARAMETERS, AND EVERY THEOREM HERE QUANTIFIES OVER ALL OF
  THEM. `denote?` takes `(M : Model)` — `Model` is `Companion/Denote.lean` §1's nine
  channels plus one effect (nilState, genChan, redChan, objChan, terminateChan,
  consChan, snocChan, contrChan, weakChan, objEffect). None of the theorems below
  assumes anything about those fields: `denote?_cons M`, `denote?_weak M`,
  `denote?_contr M` hold at EVERY `M`, and their closed forms read the field
  (`M.consChan`, `M.weakChan …`, `copyNT M …`) rather than inventing a channel. NO
  `Model` INSTANCE IS CONSTRUCTED anywhere in this file — the model is Q1's content
  (plan Q-D) and stays a parameter, exactly as it is in the table.

  HONESTY. Not one placeholder term and no `native_decide`: every claim below is
  either a definitional computation of `denote?` or a cited landed theorem. The one place a
  closed form is NOT claimed is `denote?_leteVV` (the `lete` instance): its row chain
  is exposed as the value, and the header of §4 says exactly which coherence would
  collapse it to the braid and why that collapse is not proved here.
-/
import Companion.DenoteLaws

open CategoryTheory

namespace Companion

  /-! ## 1. Two tools the elaborator needs

  `castArrow` carries an arrow along two object equalities (the table's clauses are
  level-uniform but not DEFINITIONALLY `⟨dimOf T⟩`, so reading a cell channel out of
  a natural transformation needs the transport), and `dimOf_pos` is the positivity
  `lamPoint` asks for — every clause of the object table is a positive dimension,
  which is why the Choi row closes for an ARBITRARY type and not just for the ones a
  census happens to name. -/

  /-- An arrow carried along equalities of its domain and codomain. -/
  def castArrow {X X' Y Y' : CPM} (e1 : X = X') (e2 : Y = Y') (f : X ⟶ Y) : X' ⟶ Y' :=
    e2 ▸ (e1 ▸ f)

  /-- **Every clause of the object table has a positive dimension** — the hypothesis
  `lamPoint` needs (`0 < m.dim`), discharged for EVERY dcare type by the table's own
  dimension row. -/
  theorem dimOf_pos (T : Dcare.Ty) : 0 < dimOf T := by
    induction T with
    | unit => decide
    | content => decide
    | knower => decide
    | knowledge => decide
    | value => decide
    | stream => decide
    | trace => decide
    | later T ih => rw [dimOf_later]; exact ih
    | tensor A B ihA ihB => rw [dimOf_tensor]; exact Nat.mul_pos ihA ihB
    | arrow A B ihA ihB => rw [dimOf_arrow]; exact Nat.mul_pos ihB ihA

  /-- **THE ARROW ROW FROM A NATURAL TRANSFORMATION**: a channel `objOf a ⟶ objOf b`
  read at the level-0 cell and carried into the arrow's Choi carrier by
  `denote_lam` (the table's `lam` row). This is the one place the realizer leaves
  the functor-category grain, and it is exactly S2d's `constFun_component_rigid`
  licenses it: the arrow's clause is a CONSTANT (`arrowFun`), so a natural
  transformation out of `objOf a` into it is determined by its level-0 component. -/
  noncomputable def arrowRowOf {a b : Dcare.Ty} (φ : objOf a ⟶ objOf b) :
      objOfCtx [] ⟶ objOf (.arrow a b) :=
    denote_lam (castArrow (objOf_obj a (Opposite.op 0)) (objOf_obj b (Opposite.op 0))
      (φ.app (Opposite.op 0))) (dimOf_pos a)

  /-! ## 2. `denote?` — the elaborator

  The recursion is on dcare's derivation. Every branch is one row, applied to the
  subterms' values; the typing's context equation `hs : Γ ++ Δ = E` is spent once, by
  the transport `▸`, exactly where the row's domain is `objOfCtx (Γ ++ Δ)`. -/

  /-- The `next` row at the grain the table has it: the empty context. -/
  noncomputable def nextRow : (Γ : List Dcare.Ty) → (A : Dcare.Ty) →
      (objOfCtx Γ ⟶ objOf A) → Option (objOfCtx Γ ⟶ objOf (.later A))
    | [], _, φ => some (denote_next_closed φ)
    | _ :: _, _, _ => none

  /-- The `lam` row at the grain the table has it: the empty context. -/
  noncomputable def lamRow : (Γ : List Dcare.Ty) → (a b : Dcare.Ty) →
      (objOfCtx (a :: Γ) ⟶ objOf b) → Option (objOfCtx Γ ⟶ objOf (.arrow a b))
    | [], a, b, φ => some (arrowRowOf (a := a) (b := b) φ)
    | _ :: _, _, _, _ => none

  /-- **THE ELABORATOR**: walk dcare's own `Dcare.Typed` derivation and return the
  composite of the table's rows, or `none` where the table has no row at that
  grain. Every `none` is proved (§4), and every `some` is a channel of
  `[ωᵒᵖ, CPM]` — the function cannot return anything else. -/
  noncomputable def denote? (M : Model) :
      {Γ : List Dcare.Ty} → {t : Dcare.Term} → {A : Dcare.Ty} →
        Dcare.Typed Γ t A → Option (objOfCtx Γ ⟶ objOf A)
    | _, _, _, @Dcare.Typed.var a => some (denote_var a)
    | _, _, _, @Dcare.Typed.unit => some (denote_unit)
    | _, _, _, @Dcare.Typed.nil => some (denote_nil M)
    | _, _, _, @Dcare.Typed.gen =>
        some (arrowRowOf (a := .knower) (b := .tensor .content .knower) M.genChan)
    | _, _, _, @Dcare.Typed.red =>
        some (arrowRowOf (a := .stream) (b := .knowledge) M.redChan)
    | _, _, _, @Dcare.Typed.obj =>
        some (arrowRowOf (a := .stream) (b := .value) M.objChan)
    | _, _, _, @Dcare.Typed.terminate =>
        some (arrowRowOf (a := .knower) (b := .trace) M.terminateChan)
    | _, _, _, @Dcare.Typed.pair E Γ Δ a b l r hl hr hs =>
        (denote? M hl).bind fun fl => (denote? M hr).bind fun fr =>
          some (hs ▸ denote_pair a b Γ Δ fl fr)
    | _, _, _, @Dcare.Typed.lete E Γ₁ Γ₂ a b c t body ht hb hs =>
        (denote? M ht).bind fun ft => (denote? M hb).bind fun fb =>
          some (hs ▸ denote_lete a b c Γ₁ Γ₂ ft fb)
    | _, _, _, @Dcare.Typed.cons E Γ Δ hd tl hc ht hs =>
        (denote? M hc).bind fun fc => (denote? M ht).bind fun ft =>
          some (hs ▸ denote_cons M Γ Δ fc ft)
    | _, _, _, @Dcare.Typed.snoc E Γ Δ t u ht hu hs =>
        (denote? M ht).bind fun ft => (denote? M hu).bind fun fu =>
          some (hs ▸ denote_snoc M Γ Δ ft fu)
    | _, _, _, @Dcare.Typed.contr Γ k t τ hk h =>
        (denote? M h).bind fun fh => some (denote_contr M k Γ hk fh)
    | _, _, _, @Dcare.Typed.weak Γ k t τ _hk h =>
        (denote? M h).bind fun fh => some (denote_weak M k Γ fh)
    | _, _, _, @Dcare.Typed.next Γ a t h =>
        (denote? M h).bind fun fh => nextRow Γ a fh
    | _, _, _, @Dcare.Typed.lam Γ a b body h =>
        (denote? M h).bind fun fh => lamRow Γ a b fh
    | _, _, _, @Dcare.Typed.app _ _ _ _ _ _ _ _ _ _ => none
    | _, _, _, @Dcare.Typed.fix _ _ _ _ _ => none

  /-! ## 3. The census: the terms

  One term per constructor the table covers, and one per constructor it does not.
  Each is built with dcare's OWN constructors, so the derivations below are
  derivations of the calculus being denoted — no mirror judgment, no re-declaration
  of `Dcare.Ty` or `Dcare.Term`.

  TWO STRUCTURAL FACTS THE CENSUS MEASURES (both are why the census is not the
  constructor list of Typing.lean):

  * `cons` has NO closed instance: its second premise is a `▷stream` and the only
    term former of type `stream` is `cons` itself (Typing.lean:80-83 has no other
    introduction), so `▷stream` can be inhabited only by a HYPOTHESIS. The census's
    `consVV` therefore lives at `[content, ▷stream]`.
  * `contr`/`weak` at a NON-LINEAR hypothesis are the only way to type `var 1`, and
    `contr` is the only way to type `pair (var 0) (var 0)` at a ONE-element context:
    the split rules conclude at `Γ ++ Δ`, so a two-premise term's context has at
    least two hypotheses before a structural rule collapses them. -/

  /-- `pair (var 0) (var 0)` at `[a, a]` — the smallest two-premise term. -/
  def pairVV (a : Dcare.Ty) : Dcare.Typed [a, a] (.pair (.var 0) (.var 0)) (.tensor a a) :=
    @Dcare.Typed.pair [a, a] [a] [a] a a (.var 0) (.var 0)
      (@Dcare.Typed.var a) (@Dcare.Typed.var a) rfl

  /-- `lete (pair var var) (pair var var)` at `[content, content]` — the `lete`
  instance: `t` supplies `content ⊗ content` and the body is typed at
  `content :: content :: []`, so `Γ₂ = []` and the row spends the dropped unit. -/
  def leteVV : Dcare.Typed [.content, .content]
      (.lete (.pair (.var 0) (.var 0)) (.pair (.var 0) (.var 0)))
      (.tensor .content .content) :=
    @Dcare.Typed.lete [.content, .content] [.content, .content] []
      .content .content (.tensor .content .content)
      (.pair (.var 0) (.var 0)) (.pair (.var 0) (.var 0))
      (pairVV .content) (pairVV .content) rfl

  /-- `cons (var 0) (var 0)` at `[content, ▷stream]` — see the census note above for
  why the delayed stream must be a hypothesis. -/
  def consVV : Dcare.Typed [.content, .later .stream]
      (.cons (.var 0) (.var 0)) .stream :=
    @Dcare.Typed.cons [.content, .later .stream] [.content] [.later .stream]
      (.var 0) (.var 0)
      (@Dcare.Typed.var .content) (@Dcare.Typed.var (.later .stream)) rfl

  /-- `snoc (var 0) (var 0)` at `[trace, content]`. -/
  def snocVV : Dcare.Typed [.trace, .content] (.snoc (.var 0) (.var 0)) .trace :=
    @Dcare.Typed.snoc [.trace, .content] [.trace] [.content]
      (.var 0) (.var 0)
      (@Dcare.Typed.var .trace) (@Dcare.Typed.var .content) rfl

  /-- `var 1` at `[knower, content]`, derived by `weak` over a NON-LINEAR `knower` —
  the only way to reach the second hypothesis. -/
  def weakVar : Dcare.Typed [.knower, .content] (.var 1) .content :=
    @Dcare.Typed.weak [.content] .knower (.var 0) .content rfl (@Dcare.Typed.var .content)

  /-- `pair (var 0) (var 0)` at `[knower]`, derived by `contr` over a NON-LINEAR
  `knower` — the only way a two-premise term lives at one hypothesis. -/
  def contrVV : Dcare.Typed [.knower] (.pair (.var 0) (.var 0)) (.tensor .knower .knower) :=
    @Dcare.Typed.contr [] .knower (.pair (.var 0) (.var 0)) (.tensor .knower .knower)
      rfl (pairVV .knower)

  /-- `next (var 0)` at `[content]` — the `next` row at a NON-EMPTY context. -/
  def nextVar : Dcare.Typed [.content] (.next (.var 0)) (.later .content) :=
    @Dcare.Typed.next [.content] .content (.var 0) (@Dcare.Typed.var .content)

  /-- `lam unit (var 0)` at `[]` — the `lam` row at its own grain. -/
  def lamId : Dcare.Typed [] (.lam .unit (.var 0)) (.arrow .unit .unit) :=
    @Dcare.Typed.lam [] .unit .unit (.var 0) (@Dcare.Typed.var .unit)

  /-- `app gen (var 0)` at `[knower]` — an APP-HEADED derivation, the fence's
  witness. -/
  def appGen : Dcare.Typed [.knower] (.app .gen (.var 0)) (.tensor .content .knower) :=
    @Dcare.Typed.app [.knower] [] [.knower] .knower (.tensor .content .knower)
      .gen (.var 0) @Dcare.Typed.gen (@Dcare.Typed.var .knower) rfl

  /-! ## 4. The census: what elaborates, and to what

  Every theorem in this section is a COMPUTATION of `denote?` on a term of §3 —
  `some` with an explicit closed-form channel, or `none` with the exclusion — and
  none of them is an assumption about the model. -/

  /-- **`var`**: the singleton context's clause IS the type's clause, so the row is
  the identity. -/
  theorem denote?_var_content (M : Model) :
      denote? M (@Dcare.Typed.var .content) = some (𝟙 (objOf .content)) := rfl

  /-- **`unit`**: the closed unit is the identity on the unit presheaf. -/
  theorem denote?_unit (M : Model) :
      denote? M @Dcare.Typed.unit = some (𝟙 unitFun) := rfl

  /-- **`nil`**: the empty trace is the model's point — the first row that reads a
  field, hence the first closed form that is NOT a lane channel. -/
  theorem denote?_nil (M : Model) :
      denote? M @Dcare.Typed.nil = some M.nilState := rfl

  /-- **`gen`, reached as an ARROW POINT**: the table's row `denote_gen` is the
  generator's uncurried channel; a term of arrow type needs a POINT of the Choi
  carrier, which is `arrowRowOf`. The census class is "constant at an arrow type",
  and nothing about it is model-fixed here beyond the field itself. -/
  theorem denote?_gen (M : Model) :
      denote? M @Dcare.Typed.gen =
        some (arrowRowOf (a := .knower) (b := .tensor .content .knower) M.genChan) := rfl

  /-- **`terminate`, the same class** (its closed form is the Choi point of
  `M.terminateChan`). -/
  theorem denote?_terminate (M : Model) :
      denote? M @Dcare.Typed.terminate =
        some (arrowRowOf (a := .knower) (b := .trace) M.terminateChan) := rfl

  /-- The `var` row IS the identity at the CONTEXT's clause — the shape the tensor
  of two rows consumes (`denote_var`'s declared domain is `objOfCtx [T]`, so the
  identity has to be read there and not at `objOf T`, or the rewrite is not even
  type-correct at implicit transparency; S6 measured the same seam). -/
  theorem denote_var_eq_id (T : Dcare.Ty) : denote_var T = 𝟙 (objOfCtx [T]) := rfl

  /-- The tensor of two `var` rows is the identity — `tensorFunctorMap_id` read at
  the EDGE type `denote_var` carries (`objOfCtx [T] ⟶ objOf T`), which is where the
  lemma's `F = F'` instance has to be matched by definitional equality rather than
  syntactically. -/
  theorem tensorFunctorMap_var (a b : Dcare.Ty) :
      tensorFunctorMap (denote_var a) (denote_var b)
        = 𝟙 (tensorFunctor (objOf a) (objOf b)) :=
    tensorFunctorMap_id (objOf a) (objOf b)

  /-- **`red`, the same class** (the reducer's Choi point). -/
  theorem denote?_red (M : Model) :
      denote? M @Dcare.Typed.red =
        some (arrowRowOf (a := .stream) (b := .knowledge) M.redChan) := rfl

  /-- **`obj`, the same class** (the objective's Choi point). -/
  theorem denote?_obj (M : Model) :
      denote? M @Dcare.Typed.obj =
        some (arrowRowOf (a := .stream) (b := .value) M.objChan) := rfl

  /-- **The two-premise row at its smallest instance**: the append at two singleton
  contexts is the identity (`ctxAppendNT [a] [b]` is its own flattening case), so
  the row is the tensor of the two identity rows. -/
  theorem denote_pair_vars (a b : Dcare.Ty) :
      denote_pair a b [a] [b] (denote_var a) (denote_var b)
        = 𝟙 (tensorFunctor (objOf a) (objOf b)) := by
    show ctxAppendNT [a] [b] ≫ tensorFunctorMap (denote_var a) (denote_var b)
      = 𝟙 (tensorFunctor (objOf a) (objOf b))
    rw [tensorFunctorMap_var a b,
      show ctxAppendNT [a] [b] = 𝟙 (tensorFunctor (objOf a) (objOfCtx [b])) from rfl]
    exact Category.id_comp _

  /-- **THE FIRST END-TO-END THEOREM OF THE CAMPAIGN: elaborate, denote, compute.**
  `pair (var 0) (var 0) : [content, content] ⊢ content ⊗ content` — a dcare
  derivation of §3 — denotes the IDENTITY on the 4-dimensional tensor cell. The
  computation is forced through the tensor's functor laws (`tensorFunctorMap_id`)
  and the append's flattening case; it is not a definitional identity of the term,
  and the closed form is a lane channel, not a model field. -/
  theorem denote?_pairVV (M : Model) (a : Dcare.Ty) :
      denote? M (pairVV a) = some (𝟙 (tensorFunctor (objOf a) (objOf a))) := by
    show some (denote_pair a a [a] [a] (denote_var a) (denote_var a)) = _
    rw [denote_pair_vars]
    rfl

  /-- … and its ACTION, read out: the elaborated term fixes every state of the
  4-dimensional cell. `pair (var 0) (var 0)` is dcare's smallest term whose
  denotation is a non-trivial identity. -/
  theorem denote?_pairVV_apply (M : Model) (n : ℕᵒᵖ) (ρ : Mat (Fin 4) (Fin 4)) :
      ∃ ψ : objOfCtx [.content, .content] ⟶ objOf (.tensor .content .content),
        denote? M (pairVV .content) = some ψ ∧ (ψ.app n).val ρ = ρ := by
    refine ⟨𝟙 (tensorFunctor (objOf .content) (objOf .content)), denote?_pairVV M .content, ?_⟩
    rfl

  /-- **`cons`**: the append is the flattening case, the premises are the identity
  rows, so the elaborated term IS the model's stream channel. -/
  theorem denote?_consVV (M : Model) : denote? M consVV = some M.consChan := by
    show some (ctxAppendNT [.content] [.later .stream] ≫
      tensorFunctorMap (denote_var .content) (denote_var (.later .stream)) ≫
      M.consChan) = _
    rw [tensorFunctorMap_var .content (.later .stream),
      show ctxAppendNT [.content] [.later .stream] =
        𝟙 (tensorFunctor (objOf .content) (objOfCtx [.later .stream])) from rfl]
    refine congrArg some (Eq.trans (b := 𝟙 (tensorFunctor (objOf .content)
      (objOf (.later .stream))) ≫ M.consChan) ?_ ?_)
    · exact Category.id_comp _
    · exact Category.id_comp _

  /-- **`snoc`**: the same computation on the trace's side. -/
  theorem denote?_snocVV (M : Model) : denote? M snocVV = some M.snocChan := by
    show some (ctxAppendNT [.trace] [.content] ≫
      tensorFunctorMap (denote_var .trace) (denote_var .content) ≫ M.snocChan) = _
    rw [tensorFunctorMap_var .trace .content,
      show ctxAppendNT [.trace] [.content] =
        𝟙 (tensorFunctor (objOf .trace) (objOfCtx [.content])) from rfl]
    refine congrArg some (Eq.trans (b := 𝟙 (tensorFunctor (objOf .trace)
      (objOf .content)) ≫ M.snocChan) ?_ ?_)
    · exact Category.id_comp _
    · exact Category.id_comp _

  /-- **`weak`**: the elaborated `var 1` denotes the MODEL'S DISCARD channel on the
  head factor (`M.weakChan`), which is exactly dcare's weakening read as "the
  hypothesis is not used" — the closed form is a model field, and the row carries no
  non-linearity gate (S5's finding), so nothing about `knower` is spent proving it. -/
  theorem denote?_weakVar (M : Model) :
      denote? M weakVar = some (M.weakChan (objOf .knower) (objOf .content)) := by
    show some (M.weakChan (objOf .knower) (objOfCtx [.content]) ≫
      𝟙 (objOfCtx [.content])) = some (M.weakChan (objOf .knower) (objOf .content))
    rw [Category.comp_id]
    rfl

  /-- **`contr`**: the elaborated `pair (var 0) (var 0)` at ONE hypothesis denotes
  the model's COPY channel. The row's coherence is `contrCoherence` at `Γ = []`,
  which is the copy itself (the inverse associator is not needed at the boundary). -/
  theorem denote?_contrVV (M : Model) :
      denote? M contrVV = some (copyNT M .knower (by decide)) := by
    show some (copyNT M .knower (by decide) ≫
      denote_pair .knower .knower [.knower] [.knower] (denote_var .knower) (denote_var .knower))
        = some (copyNT M .knower (by decide))
    rw [denote_pair_vars]
    exact congrArg some (Category.comp_id (copyNT M .knower (by decide)))

  /-- **`next` at the empty context: the ▷-SPINE, elaborated.** The value on
  `next^n unit` is S3's tick row, obtained here by RUNNING the elaborator rather than
  by hand: the derivation is dcare's `tickTyped`. -/
  theorem denote?_tickTyped (M : Model) (n : ℕ) :
      denote? M (tickTyped n) = some (tickRow n) := by
    induction n with
    | zero => rfl
    | succ k ih =>
        show (denote? M (tickTyped k)).bind (nextRow [] (tickTy k)) = some (tickRow (k + 1))
        rw [ih]
        rfl

  /-- **`lam` at its grain**: the body's row is a channel `objOf a ⟶ objOf b`, and
  the arrow's row is its Choi point (`arrowRowOf`). The closed form stops at the
  point: the point's own value is `lamPoint`'s (`DenoteLamFix` §5), and this census
  does not compute it further. -/
  theorem denote?_lamId (M : Model) :
      denote? M lamId = some (arrowRowOf (a := .unit) (b := .unit)
        (denote_var .unit)) := rfl

  /-- **`lete`**: the row chain, exposed. The value is the table's `lete` row at
  `Γ₂ = []` — the append, the tensor of `t`'s row with the unit context, the
  coherence (drop the trailing unit, then braid), and the body's row. See the §4
  NOTE below for what a closed form of this instance would need. -/
  theorem denote?_leteVV (M : Model) :
      denote? M leteVV =
        some (ctxAppendNT [.content, .content] [] ≫
          tensorFunctorMap (𝟙 (tensorFunctor (objOf .content) (objOf .content)))
            (𝟙 unitFun) ≫
          leteCoherence .content .content [] ≫
          𝟙 (tensorFunctor (objOf .content) (objOf .content))) := by
    show some (denote_lete .content .content (.tensor .content .content)
      [.content, .content] []
      (denote_pair .content .content [.content] [.content]
        (denote_var .content) (denote_var .content))
      (denote_pair .content .content [.content] [.content]
        (denote_var .content) (denote_var .content))) = _
    rw [denote_pair_vars]
    rfl


  /-! ### NOTE — the `lete` instance's closed form, and the piece it would spend

  `denote?_leteVV` exposes the row chain instead of a closed form on purpose. Written
  out, the value is

      (𝟙 ⊗ unitorRNT A) ≫ assocNT A A unitFun ≫ unitorRInvNT (A ⊗ A) ≫ braidNT A A

  with `A = objOf content` (the append at `[content, content]` against `[]` is its own
  cons case, and `leteCoherence content content []` is `unitorRInvNT ≫ braidNT`). The
  first three factors are all reindexings of the same state, so the composite is the
  BRAID — but "is" here is the TRIANGLE-shaped coherence `(𝟙 ⊗ η) ≫ α ≫ ρ⁻¹ = 𝟙`
  (`η` the right unitor, `α` the associator, `ρ⁻¹` its inverse-unitor form), and the
  tree does not have it: it has the associator's both inverse laws, the unitors' own
  inverse laws and naturality, and the braid's involution, but NO unitor/associator
  interaction at all (S6 measured the same absence as the `leteCoherence` residual —
  the hexagons). Closing this instance is therefore a named unit, not a one-line
  rewrite, and the missing first step is a lemma relating `kronArrow 𝟙 (permChan e)`
  to `permChan` (§1-§2 of `DenoteCtx` are all `permChan`, a `kronArrow` of one is
  not). It is named here and NOT assumed: no theorem below claims the braid.
  -/

  /-! ### The exclusions, each PROVED

  These are the census's negative half: the three constructors (classes) the table
  has no row for at the grain the derivation lives at. -/

  /-- **`app` HAS NO ROW** — `denote_app_fence` is the table's statement of
  `eval_not_tp`, and an app-headed derivation elaborates to `none`. -/
  theorem denote?_appGen (M : Model) : denote? M appGen = none := rfl

  /-- **`next` at a NON-EMPTY context**: the delay of a context that is not
  shift-fixed (Denote.lean:185-192). -/
  theorem denote?_nextVar (M : Model) : denote? M nextVar = none := rfl

  /-- **`fix`**: the row needs a `FixRow d` (S2d/S7), which the `Model` does not
  carry — so `fix` is excluded as MODEL-DATA-MISSING, not as a fence. -/
  theorem denote?_fix (M : Model) (Γ : List Dcare.Ty) (a : Dcare.Ty) (body : Dcare.Term)
      (hΓ : Dcare.AllNonLinear Γ)
      (h : Dcare.Typed Γ body (.arrow (.later a) a)) :
      denote? M (@Dcare.Typed.fix Γ a body hΓ h) = none := rfl

end Companion
