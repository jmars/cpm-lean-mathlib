/-
  Companion/DenoteObj.lean — S1 of the QGDT denotation campaign: the OBJECT
  TABLE, one clause per former of the care calculus's type syntax
  (dcare/lean/Dcare/Syntax.lean:16-27, ten formers), read as functors into the
  companion's `CPM` (`Companion/CPMCat.lean:66`).

  WHAT THIS FILE IS, AND HOW IT GREW (`S1a` -> `S1b` -> `S1c`). The plan's S1 asks for
  `objOf : Dcare.Ty → (ℕᵒᵖ ⥤ CPM)` with a clause per former, the tensor clause
  being "the LEVELWISE Kronecker ... built as a bifunctor whose TP law you PROVE
  here", and `trace` being "the finite-trace presheaf". The brief for this unit
  names the same escape hatch the plan's §5 R1 names: if the tensor bifunctor
  balloons past half the unit, ship S1a (objects without tensor) and let S1b be
  its own dispatch. MEASURED here, the tensor's TP law is NOT the obstruction —
  it is `pair_tp` (cpm-lean/Cpm/Classical.lean:365) already, layered on
  `tpSum_kron` (:320) and `matId_kron` (:352), and this file restates it at the
  campaign's grain as `tensor_ops_tp`. What is missing is one REINDEXING that
  the CPM grain forces: `CPM`'s cells are DIMENSIONS (`Mat (Fin d) (Fin d)`), so
  the Kronecker pair index `Fin a × Fin b` has to be carried to `Fin (a * b)`,
  and the transport of `IsTP` across that bijection (`isTP_matConj` with
  `finProdFinEquiv`) needs `(kronElems (finRange a) (finRange b)).map
  finProdFinEquiv = finRange (a * b)` — an enumeration identity that neither
  core nor mathlib states, and whose proof is the `Fin (a * b)` list split
  (`finRange (m + n) = (finRange m).map (Fin.castAdd n) ++ (finRange n).map
  (Fin.natAdd m)`), which is not in core either (`Init/Data/List/FinRange.lean`
  has `finRange_succ`, `finRange_succ_last`, and no additive split).
  So the tensor's OBJECTS and its TP law are here; the tensor FUNCTOR — the
  identity and composition action laws of the pointwise construction — came after
  (S1b's reindexing and arrow, S1c's two laws, §6-§11). And because a functor's arrows exist for
  every hom while `trace`'s level family has no channel this unit can prove, the
  `trace` clause is the coproduct OBJECT FAMILY, exactly the fallback the brief
  authorises: "state trace as the coproduct OBJECT family without the functor map
  and report that honestly."

  WHAT IS THEREFORE HERE. Every clause that needs no bifunctor:
  * `constFun` — the constant presheaf, and the five constant formers (`unit`,
    `content`, `knower`, `knowledge`, `value`) plus the `stream` clause;
  * `laterFun` — `▷` as precomposition with the successor (S0's
    `shiftAsFunctor`, Companion/PresheafCat.lean:285);
  * `streamFun` — the CONSTANT tower, S0's `toFunctor` on the public lane's
    `Cpm.towerP` (cpm-lean/Cpm/Tower.lean:136). The growing chain is forbidden
    here for the reason the plan's R2 gives: its contravariant restriction is
    not a channel (`Cpm.growContra_not_tp`, Cpm/Graded.lean:367), and the
    covariant chain is `Companion/Ind.lean`'s ind-object, not a presheaf;
  * `arrowFun` — the Choi carrier as a CONSTANT, OBJECTS ONLY. The fence is the
    public lane's `eval_not_tp` (cpm-lean/Cpm/Exponential.lean:104): no clause
    for the function type's evaluation can exist in this target, so the arrow's
    clause does not even try to be a function space;
  * `traceDim`/`traceObj`/`traceSummand` — the finite-trace level family, level
    `n` = the coproduct of the tensor powers of `content` up to `n`;
  * `dimAt` — the whole table at the DIMENSION grain, level-indexed (so that the
    `later` clause moves the index by one, which is the presheaf reading), with
    each clause's coherence to the functor that implements it stated as a
    theorem. This is the interface S1b's `objOf` has to agree with.

  THE DIMENSIONS ARE THE LANE'S WHERE THE LANE HAS THEM, and a MODEL CHOICE
  where it does not. `unit = 1` and `content = knower = 2` are the public lane's
  own `Cpm.Typ` (`Cpm.Denote.lean:96-110`: `Unit` for the unit, `bitAs` — the
  two-element basis — for both content and knower). `stream = 2` is `towerP`'s
  `Bool` family. `knowledge = 2` and `value = 2` are NOT derived from anything:
  dcare says only that `knowledge` is content-derived (Typing.lean:31-32) and
  that `value` is what `obj` produces (:90), and the contraction map from
  content to knowledge is `red`'s business (S2), not the object table's. Fixing
  them at the content space is a MODEL CHOICE, visible in `dimAt`, not a
  theorem. The `arrow` clause's dimension is the Choi carrier's index size
  `dim B * dim A` (the lane's `Typ.hom T U => obj U × obj T`, Denote.lean:101),
  and `tensor`'s is the product — those two ARE forced by the lane.

  WHAT S1b ADDED (§6, §7 below). The index arithmetic S1a measured as the missing
  lemma is PROVED (§6): `finRange`'s additive split at the value grain, and
  `kronElems_finRange_map_finProdFinEquiv` — the Kronecker pair index, enumerated
  row-major and carried along `finProdFinEquiv`, IS `finRange (a * b)`. With it the
  pointwise tensor's ARROW exists at the flattened grain: `kronArrow f g :
  tensorObj m p ⟶ tensorObj n q` is a channel, its TP witness is the public lane's
  `pair_tp` transported by S0's `isTP_matConj`, and `kronArrow_val` reads its
  action out. §8 is the matrix arithmetic a composition law consumes
  (`mcomp_kron`, `sumL_pair_map`, `sumL_kron4`, `sumL_swap4`).

  WHAT S1c ADDS (§9, §10, §11) — THE OBSTRUCTION S1b NAMED IS CLOSED. S1b's finding
  was that CPM's arrows are a SUBTYPE of an existential over Kraus lists, so the
  extraction `Classical.choose` is opaque and BOTH functor laws needed
  PRESENTATION-INDEPENDENCE of the Kronecker action. That independence is proved
  here, and it is one lemma, not a four-fold sum rearrangement per law:

  * §9 — THE CHOI FORM. `choi κs K b b' a a' = Σ_k K_k b a · conj (K_k b' a')` is
    a presentation's four-index tensor; `chanApply_apply` reads the action as that
    tensor summed against the state's ENTRIES, and `chanApply_matUnit` collapses
    the sum at a MATRIX UNIT. So the Choi form IS the action at matrix units —
    `choi_eq_action` — and `action_apply` reads an ARROW's action on an ARBITRARY
    matrix from its own Choi form. Two presentations of the same action therefore
    have the same Choi form, and the arrow's action is all a tensor law ever
    consumes.
  * §10 — THE TENSOR AT THE PRODUCT GRAIN. `prodAct` is the pointwise Kronecker on
    the PRODUCT index `Fin m.dim × Fin p.dim`; `prodAct_apply_pairs` says its Choi
    tensor is the PRODUCT of the two arrows' (`choi_kron`), `prodAct_id` and
    `prodAct_comp` are the two action laws, and `choi_comp` is the composite's Choi
    form. `kronArrow_prodAct` peels the `finProdFinEquiv` transport, so
    `kronArrow_map_id` and `kronArrow_map_comp` are the product-grain laws plus one
    cancellation — NO presentation is ever compared with another.
  * §11 — THE BIFUNCTOR. `tensorFunctor : (ℕᵒᵖ ⥤ CPM) → (ℕᵒᵖ ⥤ CPM) → (ℕᵒᵖ ⥤ CPM)`
    is the pointwise lift, and `tensorBifunctor : CPM × CPM ⥤ CPM` is the
    `Functor` on mathlib's product category (`prod` supplies the instance, so the
    bifunctor costs two lines on top of the laws). The `tensor` former's clause is
    `tensorFunctor`: the object table's `tensor` dimension (`dimAt_tensor`) is the
    product of the two clauses' dimensions at every level.

  WHAT IS NOT HERE, AND WHY (a correction to the campaign's dependency order).
  `objOf : Dcare.Ty → (ℕᵒᵖ ⥤ CPM)` and `objOfCtx` are NOT delivered, and the
  reason is NOT the tensor. `Dcare.Ty` has a `trace` former, so a total `objOf`
  needs a TRACE CLAUSE THAT IS A FUNCTOR, and a functor at those levels needs the
  suffix-discard restriction to be a CHANNEL: a restriction `a ⟶ b` (`b ≤ a`) has
  to map `Mat (Fin (traceDim a))` to `Mat (Fin (traceDim b))` trace-preservingly,
  i.e. it must move the discarded summands' mass somewhere in the shorter level.
  `Cpm.growContra_not_tp`'s shape is the warning: a DISCARD is not a channel, and a
  trace-preserving discard has to RESET the mass, which is a different
  construction from the presheaf's restriction. So the trace clause — the brief's
  LAST item, priced as droppable — is on `objOf`'s critical path, not after it;
  the object table's trace column stays `dimAt_trace` (the coproduct level family,
  S1a's), and this file does not fake the clause with a channel that would satisfy
  the functor laws without being the restriction.
-/
import Companion.PresheafCat
import Cpm.Classical
import Dcare.Syntax
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Range

open CategoryTheory

namespace Companion

  /-! ## 1. The constant presheaf

  `[ωᵒᵖ, CPM]`'s constant objects: the same dimension at every level, the
  identity action at every arrow. This is what the five constant formers
  denote, and it is a genuinely different functor from `streamFun` (the tower's
  arrow is the dephasing tick off the diagonal, so its levels are equal but its
  arrows are not the identity). -/

  /-- **The constant presheaf at dimension `d`.** -/
  def constFun (d : ℕ) : ℕᵒᵖ ⥤ CPM where
    obj _ := ⟨d⟩
    map _ := 𝟙 (⟨d⟩ : CPM)
    map_id _ := rfl
    map_comp _ _ := Subtype.ext (funext fun _ => rfl)

  /-- Every level of the constant presheaf is the same cell. -/
  theorem constFun_obj (d : ℕ) (n : ℕᵒᵖ) : (constFun d).obj n = ⟨d⟩ := rfl

  /-- **The constant presheaf's arrows are the identity ACTION** — not merely a
  channel that happens to be TP. This is the clause a constant former needs: the
  level does not grow, so nothing is restricted. -/
  theorem constFun_map_apply (d : ℕ) {a b : ℕᵒᵖ} (f : a ⟶ b) (ρ : Mat (Fin d) (Fin d)) :
      ((constFun d).map f).val ρ = ρ := rfl

  /-! ## 2. The five constant formers and the two functors that are not constant -/

  /-- `unit`: the trivial object `⊤`, one dimension, the lane's `Typ.unit`. -/
  def unitFun : ℕᵒᵖ ⥤ CPM := constFun 1

  /-- `content`: a bare space with NO classical structure — the lane's
  `Typ.content` (`Cpm.Denote.lean:98`, the two-element basis). -/
  def contentFun : ℕᵒᵖ ⥤ CPM := constFun 2

  /-- `knower`: the SAME space as `content` — the classical structure is the
  difference between the two sorts, and it is carried by
  `knower_clause_classical` below rather than by the dimension. -/
  def knowerFun : ℕᵒᵖ ⥤ CPM := constFun 2

  /-- `knowledge`: content-derived (dcare/lean/Dcare/Typing.lean:31-32). The
  dimension is a MODEL CHOICE — see the header. -/
  def knowledgeFun : ℕᵒᵖ ⥤ CPM := constFun 2

  /-- `value`: what `obj` produces (Typing.lean:90). The dimension is a MODEL
  CHOICE — see the header. -/
  def valueFun : ℕᵒᵖ ⥤ CPM := constFun 2

  /-- **`later T := ▷ (objOf T)`**, as a former on the table: precomposition with
  the successor (S0's `shiftAsFunctor`). Defined on functors, because `later` is
  the one former that is a functor FORMER rather than a functor. -/
  def laterFun (F : ℕᵒᵖ ⥤ CPM) : ℕᵒᵖ ⥤ CPM := shiftAsFunctor F

  /-- **The `later` clause is the shift on the INDEX**: `▷T` at level `n` is `T`
  at level `n+1`. This is the companion's reading of the public lane's
  `(▷P).obj n = P.obj (n+1)` (S0's `toFunctor_shiftP_obj`). -/
  theorem laterFun_obj (F : ℕᵒᵖ ⥤ CPM) (n : ℕᵒᵖ) :
      (laterFun F).obj n = F.obj (Opposite.op (n.unop + 1)) := rfl

  /-- **`stream`: the CONSTANT tower**, S0's bridge applied to the public lane's
  own presheaf `Cpm.towerP` — the constant `Bool` family with the dephasing tick
  as its restriction. Its basis laws are the lane's (`bitAs_nodup`,
  `bitAs_complete`) and its presheaf law is `towerP_isPresheaf`, so this clause
  is not a construction a hypothetical presheaf would satisfy: it is the lane's
  concrete one. -/
  noncomputable def streamFun : ℕᵒᵖ ⥤ CPM :=
    toFunctor towerP towerP_isPresheaf (fun _ => bitAs_nodup) (fun _ => bitAs_complete)

  /-- Every level of the stream's clause is `towerP`'s two-element level. -/
  theorem streamFun_obj (n : ℕᵒᵖ) : (streamFun).obj n = ⟨2⟩ := rfl

  /-- **The knower's clause is the CLASSICAL one.** Its arrows are the identity
  ACTION (`constFun_map_apply`), and the identity's canonical Kraus presentation
  is `idOps Bool` — which lies in the lane's classical sector
  (`isClassical_id`, cpm-lean/Cpm/Classical.lean:508). `contentFun` has the same
  dimension and no such fact: that difference IS the two sorts. -/
  theorem knower_clause_classical : IsClassical [()] (idOps Bool) := isClassical_id

  /-- **`arrow`: the Choi carrier, OBJECTS ONLY, as a constant.** The carrier of
  `A ⟿ B` is the lane's `homCarrier (obj A) (obj B) = Mat (B × A) (B × A)`
  (cpm-lean/Cpm/Exponential.lean), whose index size is `dim B * dim A`; that is
  the dimension here, held CONSTANT over the levels. There is no function-type
  clause: the public lane's `eval_not_tp` (Exponential.lean:104) and
  `currying_not_tp` (:205) refute one in this target, and the plan's W1 records
  it. -/
  def arrowFun (dA dB : ℕ) : ℕᵒᵖ ⥤ CPM := constFun (dB * dA)

  /-! ## 3. The tensor: objects, the iterated power, and the TP law

  The tensor's cell is the Kronecker product's dimension. Its complex of
  arrows is `tensor_ops_tp` below — the lane's own TP law — and the functor
  that would carry it pointwise is S1b's (see the header). -/

  /-- The tensor of two cells: the product of the dimensions. Declared `abbrev`
  so that `tensorObj m p).dim` is `m.dim * p.dim` at the transparency the
  `rewrite` tactic uses — the tensor laws below match on it. -/
  abbrev tensorObj (m m' : CPM) : CPM := ⟨m.dim * m'.dim⟩

  /-- The tensor cell's dimension is the product — the clause the `tensor` former
  needs at the object grain. -/
  theorem tensorObj_dim (m m' : CPM) : (tensorObj m m').dim = m.dim * m'.dim := rfl

  /-- The `k`-fold tensor power of a cell: `1` for `k = 0` (the unit), the
  iterated Kronecker product above it. This is the summand family the trace's
  levels are coproducts of. -/
  def tensorPow (m : CPM) : ℕ → CPM
    | 0 => ⟨1⟩
    | k + 1 => tensorObj (tensorPow m k) m

  /-- **The iterated power's dimension is the power.** -/
  theorem tensorPow_dim (m : CPM) : ∀ k : ℕ, (tensorPow m k).dim = m.dim ^ k
    | 0 => rfl
    | k + 1 => by
        show (tensorObj (tensorPow m k) m).dim = m.dim ^ (k + 1)
        rw [tensorObj_dim, tensorPow_dim m k, Nat.pow_succ]

  /-- **THE TENSOR'S TP LAW, at the campaign's grain.** The Kronecker product of
  two trace-preserving Kraus lists is trace-preserving over the product
  enumeration — i.e. the pair map `f ⊗ g` of two channels IS a channel. The
  campaign's §4(2) priced this as the ONE lemma the companion would have to
  prove; MEASURED, the public lane already has it as `pair_tp`
  (cpm-lean/Cpm/Classical.lean:365, from `tpSum_kron` :320 and `matId_kron`
  :352), so the campaign INHERITS it. What the campaign still owns is the
  `Fin (a * b)` grain, where the pair index must be reindexed along
  `finProdFinEquiv`; that is S1b's, and the header says why. -/
  theorem tensor_ops_tp {κ μ α β γ δ : Type} [DecidableEq α] [DecidableEq δ]
      (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
      (K : κ → Mat β α) (L : μ → Mat γ δ)
      (hK : IsTP βs κs K) (hL : IsTP γs μs L) :
      IsTP (kronElems βs γs) (kronElems κs μs) (fun p => kron (K p.1) (L p.2)) :=
    pair_tp βs γs κs μs K L hK hL

  /-! ## 4. The trace: the coproduct object family

  Level `n` of the finite-trace presheaf is the coproduct of the tensor powers
  of `content` up to `n` — the empty trace, the one-content trace, the
  two-content trace, and so on. The coproduct's CHANNELS are the public lane's
  (`injL_tp` :456, `injR_tp` :486, `copair_tp` :526, restated at the campaign's
  grain below), and its object at each level is `traceObj n`. What is missing is
  the FUNCTOR MAP: a restriction `n ⟶ m` (`m ≤ n`) must be a channel from the
  longer-traces space to the shorter one, i.e. the suffix must be traced out —
  a keep-and-reset channel whose identity and composition laws are an entrywise
  proof over `Fin (traceDim n)`. That is S1b's, and this file does not fake it
  with a channel that would satisfy the functor laws without being the
  restriction. -/

  /-- The `k`-th summand of the trace: the `k`-fold tensor power of `content`. -/
  def traceSummand (k : ℕ) : ℕ := 2 ^ k

  /-- **The trace's level dimension**: `0` levels of trace is the empty trace
  alone, and each further level adds the next tensor power. -/
  def traceDim : ℕ → ℕ
    | 0 => 1
    | n + 1 => traceDim n + traceSummand (n + 1)

  /-- The cell at trace level `n`. -/
  def traceObj (n : ℕ) : CPM := ⟨traceDim n⟩

  /-- The cell of the `k`-th summand. -/
  def traceSummandObj (k : ℕ) : CPM := ⟨traceSummand k⟩

  /-- Trace level `0` is the empty trace: one dimension. -/
  theorem traceDim_zero : traceDim 0 = 1 := rfl

  /-- **A level is the previous level plus one summand** — the coproduct
  decomposition, at the dimension grain. -/
  theorem trace_level_coproduct (n : ℕ) :
      (traceObj (n + 1)).dim = (traceObj n).dim + (traceSummandObj (n + 1)).dim := rfl

  /-- **The `k`-th summand IS the `k`-fold tensor power of `content`**: the
  dimension `2^k` is not a coincidence but the iterated Kronecker product's own
  dimension (`tensorPow_dim` at `content`'s cell, dimension 2). So the trace's
  level family is built from the same tensor the `tensor` clause uses. -/
  theorem traceSummand_eq_tensorPow (k : ℕ) : traceSummand k = (tensorPow ⟨2⟩ k).dim := by
    rw [tensorPow_dim]
    rfl

  /-- **The coproduct's mediating map is a channel** — `Cpm.copair_tp`
  (cpm-lean/Cpm/Colimit.lean:526) restated at the campaign's grain: the block map
  of two channels along `A ⊕ B` is TP, so the trace's level family has its
  coproduct structure inhabited by channels. This is the positive half of "CPM
  has finite coproducts"; the injections' half is `injL_tp`/`injR_tp`. -/
  theorem copair_ops_tp {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
      (αs : List α) (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
      (K : κ → Mat γ α) (L : μ → Mat γ β)
      (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs)
      (hK : IsTP γs κs K) (hL : IsTP γs μs L) :
      IsTP γs (κs.map Sum.inl ++ μs.map Sum.inr) (copairOps K L) :=
    copair_tp αs βs γs κs μs K L hndα hcα hndβ hcβ hK hL

  /-! ## 5. The whole table at the dimension grain

  `dimAt n T` is the dimension of `T`'s object at level `n`, and every clause of it
  that this file implements is tied to its functor by a theorem below. The level
  argument is what makes `later` land: `▷T` at `n` is `T` at `n+1`.

  THE INTERFACE MOVED, IN ONE COLUMN (§12-§14 below). S1a wrote this as the table an
  `objOf` "has to agree with"; the campaign's trace decision (ledger #1417) does not
  keep `trace`'s column: `dimAt`'s `trace` row is the GROWING family whose
  suffix-discard is not a channel, so §12 replaces it with the constant tower and
  §13's `dimOf` is the delivered table. `dimAt` is kept as the record of the
  rejected reading and as the dimension arithmetic the tensor/coproduct lemmas use
  (`traceSummand_eq_tensorPow`, `trace_level_coproduct`); it is NOT the interface
  `objOf` agrees with. The clauses agree former by former except the `trace` one
  (an observation, not a theorem here: stated as a lemma it would need a `trace`-free
  predicate over `Dcare.Ty`). -/

  /-- The object table, at the dimension grain, level-indexed. -/
  def dimAt (n : ℕ) : Dcare.Ty → ℕ
    | .unit => 1
    | .content => 2
    | .knower => 2
    | .knowledge => 2
    | .value => 2
    | .stream => 2
    | .trace => traceDim n
    | .later T => dimAt (n + 1) T
    | .tensor A B => dimAt n A * dimAt n B
    | .arrow A B => dimAt n B * dimAt n A

  /-- The `unit` clause is a constant of dimension one. -/
  theorem dimAt_unit (n : ℕ) : dimAt n .unit = 1 := rfl

  /-- The `content` clause is a constant of dimension two — the lane's
  `Typ.content`. -/
  theorem dimAt_content (n : ℕ) : dimAt n .content = 2 := rfl

  /-- The `knower` clause has the content's dimension: the difference between the
  sorts is the classical structure (`knower_clause_classical`), not the space. -/
  theorem dimAt_knower (n : ℕ) : dimAt n .knower = dimAt n .content := rfl

  /-- **`later` moves the LEVEL, not the dimension** — the presheaf reading of
  `▷`: `▷T` at `n` is `T` at `n+1`. -/
  theorem dimAt_later (n : ℕ) (T : Dcare.Ty) : dimAt n (.later T) = dimAt (n + 1) T := rfl

  /-- The `tensor` clause is the product of the clauses' dimensions. -/
  theorem dimAt_tensor (n : ℕ) (A B : Dcare.Ty) :
      dimAt n (.tensor A B) = dimAt n A * dimAt n B := rfl

  /-- The `arrow` clause is the Choi carrier's index size: `dim B * dim A`, the
  lane's `obj U × obj T` (`Cpm.Denote.lean:101`) — objects only, never a
  function space (see `arrowFun`). -/
  theorem dimAt_arrow (n : ℕ) (A B : Dcare.Ty) :
      dimAt n (.arrow A B) = dimAt n B * dimAt n A := rfl

  /-- The `stream` clause's dimension is `streamFun`'s level. -/
  theorem dimAt_stream (n : ℕ) : dimAt n .stream = (streamFun.obj (Opposite.op n)).dim := rfl

  /-- The `trace` clause's dimension is the trace level's cell. -/
  theorem dimAt_trace (n : ℕ) : dimAt n .trace = (traceObj n).dim := rfl

  /-- The `unit` clause's dimension is `unitFun`'s level. -/
  theorem dimAt_unit_eq (n : ℕ) : dimAt n .unit = (unitFun.obj (Opposite.op n)).dim := rfl

  /-- The `content` clause's dimension is `contentFun`'s level. -/
  theorem dimAt_content_eq (n : ℕ) : dimAt n .content = (contentFun.obj (Opposite.op n)).dim :=
    rfl

  /-- Every level of a constant clause has the same dimension — the fact that
  says a constant former's clause is `constFun`'s. -/
  theorem dimAt_content_shift (n : ℕ) : dimAt n .content = dimAt (n + 1) .content := rfl

  /-! ## 6. The index arithmetic the flattened tensor forces

  `CPM`'s cells are DIMENSIONS: a cell's matrices are `Mat (Fin d) (Fin d)`, while
  the Kronecker product lives on the PRODUCT index `α × γ` (`Cpm/Mat.lean`: "the
  tensor product's index type is the product of the two index types, not a
  flattened `Fin (m * p)`"). So the pointwise tensor's arrow has to carry its
  Kraus operators from `Fin m × Fin p` to `Fin (m * p)` along
  `finProdFinEquiv`, and `IsTP` is stated over `List.finRange d` — the canonical
  enumeration. The two lemmas below are what that transport needs, and neither is
  in core (`Init/Data/List/FinRange.lean` has `finRange_succ` and
  `finRange_succ_last`) nor in mathlib (MEASURED: no `finRange`/`castAdd` lemma
  in `Mathlib/Data/List/FinRange.lean`, no `finRange` additive split anywhere). -/

  /-- The values of `finRange` are `range`. -/
  theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.finRange_succ_last, List.map_append, List.map_map]
        rw [show (Fin.val ∘ Fin.castSucc) = (Fin.val : Fin n → ℕ) from funext (fun x => rfl)]
        rw [ih, List.range_succ]
        rfl

  /-- The length of a product enumeration. -/
  theorem length_kronElems {α γ : Type} (as : List α) (bs : List γ) :
      (kronElems as bs).length = as.length * bs.length := by
    induction as with
    | nil => simp [kronElems]
    | cons a as ih =>
        rw [kronElems, List.flatMap_cons, List.length_append, List.length_map]
        show bs.length + (kronElems as bs).length = (as.length + 1) * bs.length
        rw [ih, Nat.succ_mul]
        exact Nat.add_comm _ _

  /-- `kronElems` over a first-factor concatenation distributes. -/
  theorem kronElems_append_left {α γ : Type} (as bs : List α) (cs : List γ) :
      kronElems (as ++ bs) cs = kronElems as cs ++ kronElems bs cs := by
    simp only [kronElems, List.flatMap_append]

  /-- `kronElems` commutes with a map on the first factor. -/
  theorem kronElems_map_left {α α' γ : Type} (e : α → α') (as : List α) (cs : List γ) :
      kronElems (as.map e) cs = (kronElems as cs).map (fun p => (e p.1, p.2)) := by
    simp only [kronElems]
    induction as with
    | nil => rfl
    | cons a as ih =>
        rw [List.map_cons, List.flatMap_cons, ih, List.flatMap_cons,
          List.map_append, List.map_map]
        rfl

  /-- The value of `finProdFinEquiv` on a pair — its `toFun` read out. -/
  theorem finProdFinEquiv_val {m n : ℕ} (i : Fin m) (j : Fin n) :
      ((finProdFinEquiv (i, j) : Fin (m * n)) : ℕ) = j.val + n * i.val := rfl

  /-- The enumeration identity at the VALUE grain. This is the workhorse: the
  values are `Nat`s, so the arithmetic is `Nat`'s and no dependent index has to be
  rewritten (`List.range_add` does the split). -/
  theorem enum_val (a b : ℕ) :
      ((kronElems (List.finRange a) (List.finRange b)).map finProdFinEquiv).map Fin.val
        = List.range (a * b) := by
    induction a with
    | zero =>
        rw [List.finRange_zero, kronElems, List.flatMap_nil, List.map_nil, Nat.zero_mul,
          List.range_zero]
        rfl
    | succ a ih =>
        rw [List.finRange_succ, kronElems, List.flatMap_cons, List.map_map, List.map_append,
          List.map_map]
        rw [show ((Fin.val ∘ (⇑finProdFinEquiv : Fin (a + 1) × Fin b → Fin ((a + 1) * b)))
                ∘ (fun c => ((0 : Fin (a + 1)), c))) = (Fin.val : Fin b → ℕ) from by
          funext j
          show ((finProdFinEquiv ((0 : Fin (a + 1)), j) : Fin ((a + 1) * b)) : ℕ) = j.val
          rw [finProdFinEquiv_val]
          show j.val + b * 0 = j.val
          rw [Nat.mul_zero, Nat.add_zero]]
        rw [map_val_finRange b, ← kronElems, kronElems_map_left, List.map_map]
        rw [show ((Fin.val ∘ (⇑finProdFinEquiv : Fin (a + 1) × Fin b → Fin ((a + 1) * b)))
                ∘ (fun p : Fin a × Fin b => (Fin.succ p.1, p.2)))
              = (fun p : Fin a × Fin b => b + ((finProdFinEquiv p : Fin (a * b)) : ℕ)) from by
          funext p
          show ((finProdFinEquiv (Fin.succ p.1, p.2) : Fin ((a + 1) * b)) : ℕ)
            = b + ((finProdFinEquiv p : Fin (a * b)) : ℕ)
          rw [finProdFinEquiv_val, finProdFinEquiv_val]
          rw [show ((Fin.succ p.1 : Fin (a + 1)) : ℕ) = p.1.val + 1 from rfl]
          rw [Nat.mul_add, Nat.mul_one]
          show p.2.val + (b * p.1.val + b) = b + (p.2.val + b * p.1.val)
          ac_rfl]
        rw [show (fun p : Fin a × Fin b => b + ↑((finProdFinEquiv p : Fin (a*b))))
              = ((fun x => b + x) ∘ (Fin.val ∘
                  (⇑finProdFinEquiv : Fin a × Fin b → Fin (a * b)))) from rfl]
        rw [← List.map_map, ← List.map_map, ih, ← List.range_add]
        rw [Nat.succ_mul, Nat.add_comm (a * b) b]

  /-- **THE ENUMERATION LEMMA (S1a's measured gap).** The Kronecker pair index,
  enumerated row-major and carried along `finProdFinEquiv`, IS the canonical
  enumeration of `Fin (a * b)`. Proven through the value grain (`enum_val`) and
  `List.map_inj_right`, because a direct induction has to rewrite a `Fin` index
  inside the statement of the induction hypothesis. -/
  theorem kronElems_finRange_map_finProdFinEquiv (a b : ℕ) :
      (kronElems (List.finRange a) (List.finRange b)).map finProdFinEquiv
        = List.finRange (a * b) := by
    refine (List.map_inj_right (f := Fin.val) (fun x y h => Fin.ext h)).mp ?_
    rw [enum_val, map_val_finRange]

  /-! ## 7. The Kronecker arrow: the tensor's action at the flattened grain

  `IsChannel` (Companion/CPMCat.lean:47) is an existential over a Kraus list, so an
  arrow in `CPM` CARRIES a presentation but does not expose one; the four
  definitions below read it out (`Classical.choose` on the `IsChannel` witness).
  That is the same extraction `CPM`'s own `comp` performs, one level down.

  The Kronecker arrow's action is `matConj` of the product-grain action, and its
  channel property is `pair_tp` (cpm-lean/Cpm/Classical.lean:369: the Kronecker of
  two TP Kraus lists is TP) transported along `finProdFinEquiv` by S0's
  `isTP_matConj` — which is exactly where the enumeration lemma above is spent. -/

  /-- The chosen Kraus index of an arrow. -/
  noncomputable def chanKappa {m n : CPM} (f : m ⟶ n) : Type := Classical.choose f.property

  /-- The chosen Kraus list of an arrow. -/
  noncomputable def chanList {m n : CPM} (f : m ⟶ n) : List (chanKappa f) :=
    Classical.choose (Classical.choose_spec f.property)

  /-- The chosen Kraus operators of an arrow. -/
  noncomputable def chanOps {m n : CPM} (f : m ⟶ n) :
      chanKappa f → Mat (Fin n.dim) (Fin m.dim) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec f.property))

  /-- The chosen presentation ACTS as the arrow. -/
  theorem chanAction {m n : CPM} (f : m ⟶ n) :
      ∀ ρ, f.val ρ = chanApply (List.finRange m.dim) (chanList f) (chanOps f) ρ :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec f.property))).1

  /-- The chosen presentation is trace-preserving. -/
  theorem chanTP {m n : CPM} (f : m ⟶ n) :
      IsTP (List.finRange n.dim) (chanList f) (chanOps f) :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec f.property))).2

  /-- **THE KRONECKER ARROW**: the pointwise tensor of two channels, as a channel
  between the tensor's cells. The Kronecker pair index is carried along
  `finProdFinEquiv` on both sides, and the TP witness is `pair_tp` transported by
  `isTP_matConj` after the enumeration lemma collapses the target enumeration. -/
  noncomputable def kronArrow {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q) :
      tensorObj m p ⟶ tensorObj n q :=
    ⟨fun ρ => matConj (finProdFinEquiv) (finProdFinEquiv)
        (chanApply (kronElems (List.finRange m.dim) (List.finRange p.dim))
          (kronElems (chanList f) (chanList g))
          (fun r => kron (chanOps f r.1) (chanOps g r.2))
          (matConj (finProdFinEquiv).symm (finProdFinEquiv).symm ρ)),
     ⟨chanKappa f × chanKappa g, kronElems (chanList f) (chanList g),
      fun r => matConj (finProdFinEquiv) (finProdFinEquiv)
        (kron (chanOps f r.1) (chanOps g r.2)),
      fun ρ => by
        let ρ' : Mat (Fin (m.dim * p.dim)) (Fin (m.dim * p.dim)) := ρ
        show matConj (finProdFinEquiv) (finProdFinEquiv)
            (chanApply (kronElems (List.finRange m.dim) (List.finRange p.dim))
              (kronElems (chanList f) (chanList g))
              (fun r => kron (chanOps f r.1) (chanOps g r.2))
              (matConj (finProdFinEquiv).symm (finProdFinEquiv).symm ρ'))
          = chanApply (List.finRange (m.dim * p.dim))
              (kronElems (chanList f) (chanList g))
              (fun r => matConj (finProdFinEquiv) (finProdFinEquiv)
                (kron (chanOps f r.1) (chanOps g r.2))) ρ'
        rw [← kronElems_finRange_map_finProdFinEquiv m.dim p.dim]
        rw [← chanApply_matConj (finProdFinEquiv) (finProdFinEquiv)
          (kronElems (List.finRange m.dim) (List.finRange p.dim))
          (kronElems (chanList f) (chanList g))
          (fun r => kron (chanOps f r.1) (chanOps g r.2))
          (matConj (finProdFinEquiv).symm (finProdFinEquiv).symm ρ')]
        rw [matConj_matConj_symm],
      by
        show IsTP (List.finRange (n.dim * q.dim))
          (kronElems (chanList f) (chanList g))
          (fun r => matConj (finProdFinEquiv) (finProdFinEquiv)
            (kron (chanOps f r.1) (chanOps g r.2)))
        rw [← kronElems_finRange_map_finProdFinEquiv n.dim q.dim]
        exact isTP_matConj (finProdFinEquiv) (finProdFinEquiv)
          (kronElems (List.finRange n.dim) (List.finRange q.dim))
          (kronElems (chanList f) (chanList g))
          (fun r => kron (chanOps f r.1) (chanOps g r.2))
          (pair_tp (List.finRange n.dim) (List.finRange q.dim)
            (chanList f) (chanList g) (chanOps f) (chanOps g) (chanTP f) (chanTP g))⟩⟩

  /-- **The Kronecker arrow's action, read out** — the formula an `objOf` tensor
  clause would carry. -/
  theorem kronArrow_val {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q) :
      (kronArrow f g).val
        = fun ρ => matConj (finProdFinEquiv) (finProdFinEquiv)
            (chanApply (kronElems (List.finRange m.dim) (List.finRange p.dim))
              (kronElems (chanList f) (chanList g))
              (fun r => kron (chanOps f r.1) (chanOps g r.2))
              (matConj (finProdFinEquiv).symm (finProdFinEquiv).symm ρ)) := rfl

  /-- **The Kronecker arrow is a channel, and its TP witness is the lane's
  `pair_tp`** — stated at the grain a functor's `map` can use: the SAME arrow,
  read as a channel between the tensor cells. -/
  theorem kronArrow_isChannel {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q) :
      IsChannel (tensorObj m p) (tensorObj n q) (kronArrow f g).val :=
    (kronArrow f g).property

  /-- **The Kronecker arrow at the identity presentation** — the shape the
  identity ACTION law has to close: this is the piece S1b does NOT ship (see the
  header), and it is stated as its own theorem so the gap is visible rather than
  assumed. `chanApply` at the product grain is `chanApply` of the `idOps`
  presentation once `pair_tp`'s list is the singleton of `matId`. -/
  theorem kronArrow_id_apply {m p : CPM} (ρ : Mat (Fin (tensorObj m p).dim) (Fin (tensorObj m p).dim)) :
      (kronArrow (𝟙 m) (𝟙 p)).val ρ
        = matConj (finProdFinEquiv) (finProdFinEquiv)
            (chanApply (kronElems (List.finRange m.dim) (List.finRange p.dim))
              (kronElems (chanList (𝟙 m)) (chanList (𝟙 p)))
              (fun r => kron (chanOps (𝟙 m) r.1) (chanOps (𝟙 p) r.2))
              (matConj (finProdFinEquiv).symm (finProdFinEquiv).symm ρ)) := rfl


  /-! ## 8. The matrix arithmetic the tensor's laws will need

  These four lemmas are what a `map_comp` will consume once presentation-independence
  is available (see the header): `mcomp` of two Kronecker products is the Kronecker
  of the two `mcomp`s, and a sum over the two nested product enumerations is
  invariant under the interleaving of the two index pairs. They are proved here
  because they are ordinary and independent of the open step. -/

  /-- `mcomp` of two Kronecker products is the Kronecker of the two `mcomp`s — the
  `ℂ`-bilinearity of `kron`, on the enumeration `kronElems` (`sumL_map_kronElems`). -/
  theorem mcomp_kron {α β γ α' β' γ' : Type} (βs : List β) (βs' : List β')
      (A : Mat α β) (A' : Mat α' β') (B : Mat β γ) (B' : Mat β' γ') :
      mcomp (kronElems βs βs') (kron A A') (kron B B')
        = kron (mcomp βs A B) (mcomp βs' A' B') := by
    funext a c
    simp only [mcomp, kron]
    rw [sumL_map_congr (l := kronElems βs βs')
      (g := fun p => C.mul (C.mul (A a.1 p.1) (B p.1 c.1)) (C.mul (A' a.2 p.2) (B' p.2 c.2)))
      (fun p _ => ?_)]
    · exact sumL_map_kronElems βs βs' (fun b => C.mul (A a.1 b) (B b c.1))
        (fun b' => C.mul (A' a.2 b') (B' b' c.2))
    · simp only [C.mul_left_comm, C.mul_assoc]

  /-- A sum over a product enumeration as a nested pair of sums. -/
  theorem sumL_pair_map {α γ : Type} (as : List α) (bs : List γ) (h : α × γ → C) :
      sumL ((kronElems as bs).map h)
        = sumL (as.map (fun a => sumL (bs.map (fun c => h (a, c))))) := by
    rw [show kronElems as bs = as.flatMap (fun a => bs.map (fun c => (a, c))) from rfl,
      sumL_map_flatMap]
    congr 1
    refine List.map_congr_left (fun a _ => ?_)
    rw [List.map_map]
    rfl

  /-- The four-fold nested form of a sum over two product enumerations. -/
  theorem sumL_kron4 {κ μ ν σ : Type} (κs : List κ) (μs : List μ) (νs : List ν) (σs : List σ)
      (f : κ → μ → ν → σ → C) :
      sumL ((kronElems (kronElems κs μs) (kronElems νs σs)).map
          (fun p => f p.1.1 p.1.2 p.2.1 p.2.2))
        = sumL (κs.map (fun a => sumL (μs.map (fun b => sumL (νs.map (fun c =>
            sumL (σs.map (fun d => f a b c d)))))))) := by
    rw [sumL_pair_map (kronElems κs μs) (kronElems νs σs)
      (fun p => f p.1.1 p.1.2 p.2.1 p.2.2)]
    rw [sumL_pair_map κs μs
      (fun a => sumL ((kronElems νs σs).map (fun c => f a.1 a.2 c.1 c.2)))]
    refine sumL_map_congr (l := κs) (fun a _ => ?_)
    refine sumL_map_congr (l := μs) (fun b _ => ?_)
    exact sumL_pair_map νs σs (fun c => f a b c.1 c.2)

  /-- **The index transposition.** A sum over the two nested product enumerations
  does not depend on how the two index pairs are interleaved — the arrow of a
  tensor of composites and the composite of two tensors live on the two orders
  `(κ₁ × μ₁) × (κ₂ × μ₂)` and `(κ₁ × κ₂) × (μ₁ × μ₂)`. -/
  theorem sumL_swap4 {κ μ ν σ : Type} (κs : List κ) (μs : List μ) (νs : List ν) (σs : List σ)
      (f : κ → μ → ν → σ → C) :
      sumL ((kronElems (kronElems κs μs) (kronElems νs σs)).map
          (fun p => f p.1.1 p.1.2 p.2.1 p.2.2))
        = sumL ((kronElems (kronElems κs νs) (kronElems μs σs)).map
          (fun p => f p.1.1 p.2.1 p.1.2 p.2.2)) := by
    rw [sumL_kron4 κs μs νs σs f, sumL_kron4 κs νs μs σs (fun a c b d => f a b c d)]
    refine sumL_map_congr (l := κs) (fun a _ => ?_)
    exact sumL_comm μs νs (fun b c => sumL (σs.map (fun d => f a b c d)))

  /-! ## 9. The Choi form of a channel action

  `chanApply` is written as `msuml` of sandwiches, which is the form `cpm_comp`
  composes in. The tensor's laws need the OTHER form: the action read as a
  four-index tensor against the state's ENTRIES. `choi` is that tensor for a
  presentation, `chanApply_apply` is the bridge, and the payoff is
  `choi_eq_action`: two presentations of the SAME action have the SAME Choi form,
  because the Choi form is the action AT MATRIX UNITS. That identity is what the
  tensor's two functor laws are blocked on (the header's S1b finding), and it is
  proved here. -/

  /-- The four-index (Choi) form of a Kraus presentation:
  `Φ b b' a a' = Σ_k K_k b a · conj (K_k b' a')`. -/
  def choi {κ α β : Type} (κs : List κ) (K : κ → Mat β α) (b b' : β) (a a' : α) : C :=
    sumL (κs.map (fun k => C.mul (K k b a) (C.conj (K k b' a'))))

  /-- The scalar reordering each Choi entry needs: `(x y) z = (x z) y`. -/
  theorem mul_mul_swap (x y z : C) : C.mul (C.mul x y) z = C.mul (C.mul x z) y := by
    rw [C.mul_assoc, C.mul_assoc, C.mul_comm y z]

  /-- `(x y) (z w) = (x z) (y w)`. -/
  theorem mul_mul_mul_mul (x y z w : C) :
      C.mul (C.mul x y) (C.mul z w) = C.mul (C.mul x z) (C.mul y w) := by
    rw [C.mul_assoc, C.mul_assoc, C.mul_left_comm y z w]

  /-- One sandwich in Choi form: `Σ_{a,a'} Φ b b' a a' · X a a'`. -/
  theorem kSandwich_apply {α β : Type} (αs : List α) (K : Mat β α) (X : Mat α α)
      (b b' : β) :
      kSandwich αs K X b b'
        = sumL (αs.map (fun a' => sumL (αs.map
            (fun a => C.mul (C.mul (K b a) (C.conj (K b' a'))) (X a a'))))) := by
    simp only [kSandwich, mcomp, dagger]
    refine sumL_map_congr (fun a' _ => ?_)
    rw [sumL_map_mul_right (C.conj (K b' a')) αs (fun a => C.mul (K b a) (X a a'))]
    exact sumL_map_congr (fun a _ => mul_mul_swap (K b a) (X a a') (C.conj (K b' a')))

  /-- **`chanApply` in Choi form**, at the product grain: the action's entry
  `(b, b')` is the Choi form summed against the state's entries. Each sandwich's
  two `mcomp`s become sums (`kSandwich_apply`), the Kraus sum commutes past the
  two index sums (`sumL_comm` twice), and the state's entry leaves the Kraus sum
  (`sumL_map_mul_right`). -/
  theorem chanApply_apply {κ α β : Type} (αs : List α) (κs : List κ)
      (K : κ → Mat β α) (ρ : Mat α α) (b b' : β) :
      chanApply αs κs K ρ b b'
        = sumL (αs.map (fun a => sumL (αs.map (fun a' =>
            C.mul (choi κs K b b' a a') (ρ a a'))))) := by
    rw [chanApply, msuml_apply, map_map_apply]
    simp only [kSandwich_apply]
    -- Σ_k Σ_{a'} Σ_a g k a' a  ->  Σ_a Σ_{a'} Σ_k g k a' a
    rw [sumL_map_congr (l := κs) (f := fun k => sumL (αs.map (fun a' => sumL (αs.map
          (fun a => C.mul (C.mul (K k b a) (C.conj (K k b' a'))) (ρ a a'))))))
        (g := fun k => sumL (αs.map (fun a => sumL (αs.map (fun a' =>
          C.mul (C.mul (K k b a) (C.conj (K k b' a'))) (ρ a a'))))))
        (fun k _ => sumL_comm αs αs (fun a' a =>
          C.mul (C.mul (K k b a) (C.conj (K k b' a'))) (ρ a a')))]
    rw [sumL_comm κs αs (fun k a => sumL (αs.map (fun a' =>
      C.mul (C.mul (K k b a) (C.conj (K k b' a'))) (ρ a a'))))]
    refine sumL_map_congr (fun a _ => ?_)
    rw [sumL_comm κs αs (fun k a' => C.mul (C.mul (K k b a) (C.conj (K k b' a'))) (ρ a a'))]
    refine sumL_map_congr (fun a' _ => ?_)
    exact (sumL_map_mul_right (ρ a a') κs
      (fun k => C.mul (K k b a) (C.conj (K k b' a')))).symm

  /-- The matrix unit `E_{a a'}`. -/
  def matUnit {α : Type} [DecidableEq α] (a a' : α) : Mat α α :=
    fun x y => if x = a ∧ y = a' then C.one else C.zero

  /-- `z · E_{a a'} x y`, as a nested `if` a sum can project with. -/
  theorem mul_matUnit {α : Type} [DecidableEq α] (z : C) (x y a a' : α) :
      C.mul z (matUnit a a' x y)
        = if y = a' then (if x = a then z else C.zero) else C.zero := by
    by_cases hx : x = a <;> by_cases hy : y = a' <;>
      simp [matUnit, hx, hy, C.mul_zero, C.mul_one]

  /-- **A two-index projection collapses**: summing `E_{a0 a0'}`'s entries against
  `F` gives `F a0 a0'` on a nodup, complete enumeration. -/
  theorem sum_pair_ite {α : Type} [DecidableEq α] (ls : List α) (hnd : ls.Nodup)
      (hc : ∀ a, a ∈ ls)
      (a0 a0' : α) (F : α → α → C) :
      sumL (ls.map (fun a => sumL (ls.map (fun a' =>
          C.mul (if a = a0 ∧ a' = a0' then C.one else C.zero) (F a a'))))) = F a0 a0' := by
    refine Eq.trans (sumL_map_congr (l := ls) (f := fun a => sumL (ls.map (fun a' =>
        C.mul (if a = a0 ∧ a' = a0' then C.one else C.zero) (F a a'))))
      (g := fun a => sumL (ls.map (fun a' =>
        if a' = a0' then (if a = a0 then F a a' else C.zero) else C.zero)))
      (fun a _ => ?_)) ?_
    · refine sumL_map_congr (fun a' _ => ?_)
      by_cases ha : a = a0 <;> by_cases ha' : a' = a0' <;>
        simp [ha, ha', C.one_mul, C.zero_mul]
    · refine Eq.trans (sumL_map_congr (l := ls)
        (g := fun a => if a = a0 then F a a0' else C.zero) (fun a _ => ?_)) ?_
      · exact sumL_map_ite a0' (fun a' => if a = a0 then F a a' else C.zero) ls hnd (hc a0')
      · exact sumL_map_ite a0 (fun a => F a a0') ls hnd (hc a0)

  /-- **A channel at a matrix unit is its Choi form** — the presentation does not
  show: `chanApply_apply` at `E_{a0 a0'}` and the projection collapse. -/
  theorem chanApply_matUnit {κ α β : Type} [DecidableEq α] (αs : List α)
      (hnd : αs.Nodup) (hc : ∀ a, a ∈ αs) (κs : List κ) (K : κ → Mat β α)
      (a0 a0' : α) (b b' : β) :
      chanApply αs κs K (matUnit a0 a0') b b' = choi κs K b b' a0 a0' := by
    rw [chanApply_apply]
    refine Eq.trans (sumL_map_congr (l := αs) (fun a _ => sumL_map_congr (l := αs)
      (fun a' _ => C.mul_comm (choi κs K b b' a a') (matUnit a0 a0' a a')))) ?_
    exact sum_pair_ite αs hnd hc a0 a0' (fun a a' => choi κs K b b' a a')

  /-- **PRESENTATION-INDEPENDENCE, the core lemma.** An arrow's Choi form is the
  arrow's ACTION at matrix units, so it does not depend on the presentation
  `Classical.choose` returned: `choi_eq_action` reads the chosen Kraus list out,
  and any other presentation of the same action has the same four-index tensor.
  This is the statement S1b's finding priced as the tensor's obstruction. -/
  theorem choi_eq_action {m n : CPM} (f : m ⟶ n) (b b' : Fin n.dim) (a a' : Fin m.dim) :
      choi (chanList f) (chanOps f) b b' a a' = f.val (matUnit a a') b b' := by
    rw [chanAction f]
    exact (chanApply_matUnit (List.finRange m.dim) (List.nodup_finRange m.dim)
      (fun a => List.mem_finRange a) (chanList f) (chanOps f) a a' b b').symm

  /-- **An arrow's action on ANY matrix, in its Choi form** — the one lemma every
  tensor law below is written against. -/
  theorem action_apply {m n : CPM} (f : m ⟶ n) (M : Mat (Fin m.dim) (Fin m.dim))
      (c c' : Fin n.dim) :
      f.val M c c' = sumL ((List.finRange m.dim).map (fun a =>
        sumL ((List.finRange m.dim).map (fun a' =>
          C.mul (choi (chanList f) (chanOps f) c c' a a') (M a a'))))) := by
    rw [chanAction f, chanApply_apply]
  /-! ## 10. The product-grain tensor action and its Choi form

  `prodAct` is the pointwise Kronecker of two arrows' chosen presentations, on the
  PRODUCT index `Fin m.dim × Fin p.dim` (the lane's `kron` index type); `kronArrow`
  is this action carried along `finProdFinEquiv`. The point of the section is
  `prodAct_apply`: the tensor's Choi tensor is the PRODUCT of the two arrows'
  Choi tensors, so — with `choi_eq_action` — the tensor action depends only on the
  two ACTIONS and never on the presentations. -/

  /-- The Kronecker product of two presentations' Choi forms is the Choi form of
  the Kronecker list: `Φ_{K ⊗ L} = Φ_K ⊗ Φ_L` entrywise. -/
  theorem choi_kron {κ μ α β γ δ : Type} (κs : List κ) (μs : List μ)
      (K : κ → Mat β α) (L : μ → Mat γ δ) (b b' : β) (d d' : γ) (a a' : α) (c c' : δ) :
      choi (kronElems κs μs) (fun r => kron (K r.1) (L r.2))
          (b, d) (b', d') (a, c) (a', c')
        = C.mul (choi κs K b b' a a') (choi μs L d d' c c') := by
    simp only [choi, kron, C.conj_mul]
    refine Eq.trans (sumL_map_congr (l := kronElems κs μs)
      (f := fun r => C.mul (C.mul (K r.1 b a) (L r.2 d c))
        (C.mul (C.conj (K r.1 b' a')) (C.conj (L r.2 d' c'))))
      (g := fun r => C.mul (C.mul (K r.1 b a) (C.conj (K r.1 b' a')))
        (C.mul (L r.2 d c) (C.conj (L r.2 d' c'))))
      (fun r _ => mul_mul_mul_mul (K r.1 b a) (L r.2 d c)
        (C.conj (K r.1 b' a')) (C.conj (L r.2 d' c')))) ?_
    exact sumL_map_kronElems κs μs (fun k => C.mul (K k b a) (C.conj (K k b' a')))
      (fun l => C.mul (L l d c) (C.conj (L l d' c')))

  /-- **The product-grain tensor action**: the pointwise Kronecker of the two
  arrows' chosen presentations, on the product index. -/
  noncomputable def prodAct {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q) :
      Mat (Fin m.dim × Fin p.dim) (Fin m.dim × Fin p.dim) →
        Mat (Fin n.dim × Fin q.dim) (Fin n.dim × Fin q.dim) :=
    fun ρ => chanApply (kronElems (List.finRange m.dim) (List.finRange p.dim))
      (kronElems (chanList f) (chanList g))
      (fun r => kron (chanOps f r.1) (chanOps g r.2)) ρ

  /-- **The tensor's Choi form is the product of the two Choi forms** — the entry
  formula every tensor law below is read off. -/
  theorem prodAct_apply {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q)
      (ρ : Mat (Fin m.dim × Fin p.dim) (Fin m.dim × Fin p.dim))
      (b b' : Fin n.dim) (d d' : Fin q.dim) :
      prodAct f g ρ (b, d) (b', d')
        = sumL ((List.finRange m.dim).map (fun a =>
            sumL ((List.finRange m.dim).map (fun a' =>
              sumL ((List.finRange p.dim).map (fun c =>
                sumL ((List.finRange p.dim).map (fun c' =>
                  C.mul (C.mul (choi (chanList f) (chanOps f) b b' a a')
                              (choi (chanList g) (chanOps g) d d' c c'))
                        (ρ (a, c) (a', c')))))))))) := by
    rw [prodAct, chanApply_apply, ← sumL_map_kronElems_flat]
    refine Eq.trans (sumL_map_congr (l := kronElems (kronElems (List.finRange m.dim)
        (List.finRange p.dim)) (kronElems (List.finRange m.dim) (List.finRange p.dim)))
      (fun P _ => congrArg (fun z => C.mul z (ρ P.1 P.2))
        (choi_kron (chanList f) (chanList g) (chanOps f) (chanOps g)
          b b' d d' P.1.1 P.2.1 P.1.2 P.2.2))) ?_
    refine Eq.trans (sumL_kron4 (List.finRange m.dim) (List.finRange p.dim)
      (List.finRange m.dim) (List.finRange p.dim)
      (fun a c a' c' => C.mul (C.mul (choi (chanList f) (chanOps f) b b' a a')
        (choi (chanList g) (chanOps g) d d' c c')) (ρ (a, c) (a', c')))) ?_
    refine sumL_map_congr (l := List.finRange m.dim) (fun a _ => ?_)
    exact sumL_comm (List.finRange p.dim) (List.finRange m.dim)
      (fun c a' => sumL ((List.finRange p.dim).map (fun c' =>
        C.mul (C.mul (choi (chanList f) (chanOps f) b b' a a')
          (choi (chanList g) (chanOps g) d d' c c')) (ρ (a, c) (a', c')))))
  /-- The two orientations of the projection condition: `a = a0` (sum variable
  first) and `a0 = a` (target first) are the same scalar. -/
  theorem ite_pair_eq {α : Type} [DecidableEq α] (a a' a0 a0' : α) :
      (if a = a0 ∧ a' = a0' then C.one else C.zero)
        = (if a0 = a ∧ a0' = a' then C.one else C.zero) := by
    by_cases h : a = a0 <;> by_cases h' : a' = a0' <;> simp [h, h', eq_comm]

  /-- `sum_pair_ite` in the target-first orientation — the form the identity
  arrow's Choi entries take (`matUnit a a' b b'`). -/
  theorem sum_pair_ite_rev {α : Type} [DecidableEq α] (ls : List α) (hnd : ls.Nodup)
      (hc : ∀ a, a ∈ ls) (a0 a0' : α) (F : α → α → C) :
      sumL (ls.map (fun a => sumL (ls.map (fun a' =>
          C.mul (if a0 = a ∧ a0' = a' then C.one else C.zero) (F a a'))))) = F a0 a0' := by
    refine Eq.trans (sumL_map_congr (l := ls) (fun a _ => sumL_map_congr (l := ls)
      (fun a' _ => congrArg (fun z => C.mul z (F a a')) (ite_pair_eq a a' a0 a0').symm))) ?_
    exact sum_pair_ite ls hnd hc a0 a0' F

  /-- **The identity's tensor is the identity**: `prodAct` at two identity
  arrows is the identity ACTION on the product index. Both Choi forms are the
  matrix unit's (`choi_eq_action` at `𝟙`), and the four index sums collapse. -/
  theorem prodAct_id (m p : CPM)
      (σ : Mat (Fin m.dim × Fin p.dim) (Fin m.dim × Fin p.dim)) :
      prodAct (𝟙 m) (𝟙 p) σ = σ := by
    funext bd bd'
    obtain ⟨b, d⟩ := bd
    obtain ⟨b', d'⟩ := bd'
    rw [prodAct_apply]
    have hf : ∀ (a a' : Fin m.dim), choi (chanList (𝟙 m)) (chanOps (𝟙 m)) b b' a a'
        = if b = a ∧ b' = a' then C.one else C.zero := by
      intro a a'
      rw [choi_eq_action]
      show matUnit a a' b b' = (if b = a ∧ b' = a' then C.one else C.zero)
      rfl
    have hg : ∀ (c c' : Fin p.dim), choi (chanList (𝟙 p)) (chanOps (𝟙 p)) d d' c c'
        = if d = c ∧ d' = c' then C.one else C.zero := by
      intro c c'
      rw [choi_eq_action]
      show matUnit c c' d d' = (if d = c ∧ d' = c' then C.one else C.zero)
      rfl
    simp only [hf, hg]
    have hstep : ∀ (a a' : Fin m.dim),
        sumL ((List.finRange p.dim).map (fun c => sumL ((List.finRange p.dim).map (fun c' =>
          C.mul (C.mul (if b = a ∧ b' = a' then C.one else C.zero)
                    (if d = c ∧ d' = c' then C.one else C.zero)) (σ (a, c) (a', c'))))))
        = C.mul (if b = a ∧ b' = a' then C.one else C.zero) (σ (a, d) (a', d')) := by
      intro a a'
      refine Eq.trans (sumL_map_congr (l := List.finRange p.dim)
        (f := fun c => sumL ((List.finRange p.dim).map (fun c' =>
          C.mul (C.mul (if b = a ∧ b' = a' then C.one else C.zero)
                    (if d = c ∧ d' = c' then C.one else C.zero)) (σ (a, c) (a', c')))))
        (g := fun c => C.mul (if b = a ∧ b' = a' then C.one else C.zero)
          (sumL ((List.finRange p.dim).map (fun c' =>
            C.mul (if d = c ∧ d' = c' then C.one else C.zero) (σ (a, c) (a', c'))))))
        (fun c _ => ?_)) ?_
      · refine Eq.trans (sumL_map_congr (l := List.finRange p.dim)
          (f := fun c' => C.mul (C.mul (if b = a ∧ b' = a' then C.one else C.zero)
              (if d = c ∧ d' = c' then C.one else C.zero)) (σ (a, c) (a', c')))
          (g := fun c' => C.mul (if b = a ∧ b' = a' then C.one else C.zero)
            (C.mul (if d = c ∧ d' = c' then C.one else C.zero) (σ (a, c) (a', c'))))
          (fun c' _ => C.mul_assoc _ _ _)) ?_
        exact (sumL_map_mul_left (if b = a ∧ b' = a' then C.one else C.zero)
          (List.finRange p.dim) (fun c' =>
            C.mul (if d = c ∧ d' = c' then C.one else C.zero) (σ (a, c) (a', c')))).symm
      · refine Eq.trans (sumL_map_mul_left (if b = a ∧ b' = a' then C.one else C.zero)
          (List.finRange p.dim) (fun c => sumL ((List.finRange p.dim).map (fun c' =>
            C.mul (if d = c ∧ d' = c' then C.one else C.zero) (σ (a, c) (a', c')))))).symm ?_
        exact congrArg (fun z => C.mul (if b = a ∧ b' = a' then C.one else C.zero) z)
          (sum_pair_ite_rev (List.finRange p.dim) (List.nodup_finRange p.dim)
            (fun c => List.mem_finRange c) d d' (fun c c' => σ (a, c) (a', c')))
    refine Eq.trans (sumL_map_congr (l := List.finRange m.dim)
      (fun a _ => sumL_map_congr (l := List.finRange m.dim) (fun a' _ => hstep a a'))) ?_
    exact sum_pair_ite_rev (List.finRange m.dim) (List.nodup_finRange m.dim)
      (fun a => List.mem_finRange a) b b' (fun a a' => σ (a, d) (a', d'))
  /-- **`kronArrow` is `prodAct` carried along `finProdFinEquiv`** — the bridge
  between the arrow S1b built and the product-grain action the laws are read
  off. -/
  theorem kronArrow_prodAct {M N P Q : CPM} (f : M ⟶ N) (g : P ⟶ Q)
      (ρ : Mat (Fin (tensorObj M P).dim) (Fin (tensorObj M P).dim)) :
      (kronArrow f g).val ρ =
        matConj (finProdFinEquiv) (finProdFinEquiv)
          (prodAct f g (matConj (finProdFinEquiv).symm (finProdFinEquiv).symm ρ)) := rfl

  /-- **`map_id`**: the tensor of two identities IS the identity arrow. -/
  theorem kronArrow_map_id (M P : CPM) : kronArrow (𝟙 M) (𝟙 P) = 𝟙 (tensorObj M P) := by
    refine Subtype.ext ?_
    funext ρ
    rw [kronArrow_prodAct, prodAct_id]
    exact matConj_matConj_symm _ _ ρ
  /-- The product-grain Choi entry of a pair of arrows:
  `Φf b b' P · Φg d d' P'`. -/
  noncomputable def kronChoi {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q) (b b' : Fin n.dim) (d d' : Fin q.dim)
      (P P' : Fin m.dim × Fin p.dim) : C :=
    C.mul (choi (chanList f) (chanOps f) b b' P.1 P'.1)
          (choi (chanList g) (chanOps g) d d' P.2 P'.2)

  /-- One CONTRACTED Choi pair: `Φh c c' mid · Φf mid a a'` over the middle index
  pair `mid`. The composite's Choi form is the sum of these. -/
  noncomputable def kronFactor {m n r : CPM} (f : m ⟶ n) (h : n ⟶ r)
      (c c' : Fin r.dim) (a a' : Fin m.dim) (mid : Fin n.dim × Fin n.dim) : C :=
    C.mul (choi (chanList h) (chanOps h) c c' mid.1 mid.2)
          (choi (chanList f) (chanOps f) mid.1 mid.2 a a')

  /-- **`choi_comp`**: the composite arrow's Choi form is the two Choi forms
  contracted over the middle index — the law the tensor's `map_comp` consumes.
  It is read off the ACTIONS (`action_apply`) and `choi_eq_action`, so no
  presentation is ever compared with another. -/
  theorem choi_comp {m n r : CPM} (f : m ⟶ n) (h : n ⟶ r)
      (c c' : Fin r.dim) (a a' : Fin m.dim) :
      choi (chanList (f ≫ h)) (chanOps (f ≫ h)) c c' a a'
        = sumL ((kronElems (List.finRange n.dim) (List.finRange n.dim)).map
            (fun q => kronFactor f h c c' a a' q)) := by
    rw [choi_eq_action, channel_comp_apply, action_apply h]
    simp only [kronFactor]
    refine Eq.trans (sumL_map_congr (l := List.finRange n.dim) (fun b _ =>
      sumL_map_congr (l := List.finRange n.dim) (fun b' _ =>
        congrArg (fun z => C.mul (choi (chanList h) (chanOps h) c c' b b') z)
          (choi_eq_action f b b' a a').symm))) ?_
    exact (sumL_map_kronElems_flat (List.finRange n.dim) (List.finRange n.dim)
      (fun b b' => C.mul (choi (chanList h) (chanOps h) c c' b b')
        (choi (chanList f) (chanOps f) b b' a a'))).symm

  /-- **The tensor's Choi form, at the pair-of-pairs grain** — the same content as
  `prodAct_apply`, in the enumeration the composition law contracts over. -/
  theorem prodAct_apply_pairs {m n p q : CPM} (f : m ⟶ n) (g : p ⟶ q)
      (ρ : Mat (Fin m.dim × Fin p.dim) (Fin m.dim × Fin p.dim))
      (b b' : Fin n.dim) (d d' : Fin q.dim) :
      prodAct f g ρ (b, d) (b', d')
        = sumL ((kronElems (kronElems (List.finRange m.dim) (List.finRange p.dim))
              (kronElems (List.finRange m.dim) (List.finRange p.dim))).map
            (fun P => C.mul (kronChoi f g b b' d d' P.1 P.2) (ρ P.1 P.2))) := by
    rw [prodAct, chanApply_apply, ← sumL_map_kronElems_flat]
    refine sumL_map_congr (fun P _ => ?_)
    rw [kronChoi, choi_kron (chanList f) (chanList g) (chanOps f) (chanOps g)
      b b' d d' P.1.1 P.2.1 P.1.2 P.2.2]

  /-- The four-factor association the composition law needs:
  `(a b) ((c d) e) = ((a c) (b d)) e`. -/
  theorem mul_quad_assoc (a b c d e : C) :
      C.mul (C.mul a b) (C.mul (C.mul c d) e)
        = C.mul (C.mul (C.mul a c) (C.mul b d)) e := by
    rw [← C.mul_assoc, mul_mul_mul_mul a b c d, C.mul_assoc]

  /-- **The contraction at the heart of `map_comp`**: the sum over the middle
  pair-of-pairs factors into the two composites' Choi forms. `sumL_swap4` moves
  the interleaved index pairs apart, `sumL_map_kronElems` factors the sum, and
  `choi_comp` reads each factor as a composite. -/
  theorem sum_choi_factor {m n r p q s : CPM} (f : m ⟶ n) (h : n ⟶ r)
      (g : p ⟶ q) (k : q ⟶ s) (c c' : Fin r.dim) (e e' : Fin s.dim)
      (a a' : Fin m.dim) (b b' : Fin p.dim) :
      sumL ((kronElems (kronElems (List.finRange n.dim) (List.finRange q.dim))
          (kronElems (List.finRange n.dim) (List.finRange q.dim))).map (fun Q =>
          C.mul (kronFactor f h c c' a a' (Q.1.1, Q.2.1))
                (kronFactor g k e e' b b' (Q.1.2, Q.2.2))))
        = C.mul (choi (chanList (f ≫ h)) (chanOps (f ≫ h)) c c' a a')
                (choi (chanList (g ≫ k)) (chanOps (g ≫ k)) e e' b b') := by
    rw [sumL_swap4 (List.finRange n.dim) (List.finRange q.dim)
      (List.finRange n.dim) (List.finRange q.dim)
      (fun x y z w => C.mul (kronFactor f h c c' a a' (x, z))
        (kronFactor g k e e' b b' (y, w)))]
    rw [sumL_map_kronElems (kronElems (List.finRange n.dim) (List.finRange n.dim))
      (kronElems (List.finRange q.dim) (List.finRange q.dim))
      (fun p1 => kronFactor f h c c' a a' p1)
      (fun p2 => kronFactor g k e e' b b' p2)]
    rw [← choi_comp f h c c' a a', ← choi_comp g k e e' b b']

  /-- **`map_comp` at the product grain**: the pointwise tensor is functorial in
  both arguments. Both sides are Choi contractions (`prodAct_apply_pairs`), the
  outer product distributes, the two sums commute, `sum_choi_factor` contracts
  the middle, and `choi_comp` is where the composites enter. No presentation is
  compared with another: every step is either a sum law or `choi_eq_action`. -/
  theorem prodAct_comp {m n r p q s : CPM} (f : m ⟶ n) (h : n ⟶ r)
      (g : p ⟶ q) (k : q ⟶ s)
      (σ : Mat (Fin m.dim × Fin p.dim) (Fin m.dim × Fin p.dim)) :
      prodAct h k (prodAct f g σ) = prodAct (f ≫ h) (g ≫ k) σ := by
    funext cd cd'
    obtain ⟨c, e⟩ := cd
    obtain ⟨c', e'⟩ := cd'
    rw [prodAct_apply_pairs]
    trans sumL ((kronElems (kronElems (List.finRange n.dim) (List.finRange q.dim))
        (kronElems (List.finRange n.dim) (List.finRange q.dim))).map (fun Q =>
          sumL ((kronElems (kronElems (List.finRange m.dim) (List.finRange p.dim))
            (kronElems (List.finRange m.dim) (List.finRange p.dim))).map (fun P =>
              C.mul (kronChoi h k c c' e e' Q.1 Q.2)
                    (C.mul (kronChoi f g Q.1.1 Q.2.1 Q.1.2 Q.2.2 P.1 P.2) (σ P.1 P.2))))))
    · exact sumL_map_congr (fun Q _ => by
        rw [prodAct_apply_pairs f g σ Q.1.1 Q.2.1 Q.1.2 Q.2.2]
        exact sumL_map_mul_left _ _ _)
    trans sumL ((kronElems (kronElems (List.finRange m.dim) (List.finRange p.dim))
        (kronElems (List.finRange m.dim) (List.finRange p.dim))).map (fun P =>
          sumL ((kronElems (kronElems (List.finRange n.dim) (List.finRange q.dim))
            (kronElems (List.finRange n.dim) (List.finRange q.dim))).map (fun Q =>
              C.mul (kronChoi h k c c' e e' Q.1 Q.2)
                    (C.mul (kronChoi f g Q.1.1 Q.2.1 Q.1.2 Q.2.2 P.1 P.2) (σ P.1 P.2))))))
    · exact sumL_comm
        (kronElems (kronElems (List.finRange n.dim) (List.finRange q.dim))
          (kronElems (List.finRange n.dim) (List.finRange q.dim)))
        (kronElems (kronElems (List.finRange m.dim) (List.finRange p.dim))
          (kronElems (List.finRange m.dim) (List.finRange p.dim)))
        (fun Q P => C.mul (kronChoi h k c c' e e' Q.1 Q.2)
          (C.mul (kronChoi f g Q.1.1 Q.2.1 Q.1.2 Q.2.2 P.1 P.2) (σ P.1 P.2)))
    trans sumL ((kronElems (kronElems (List.finRange m.dim) (List.finRange p.dim))
        (kronElems (List.finRange m.dim) (List.finRange p.dim))).map
      (fun P => C.mul (kronChoi (f ≫ h) (g ≫ k) c c' e e' P.1 P.2) (σ P.1 P.2)))
    · exact sumL_map_congr (fun P _ => by
        trans sumL ((kronElems (kronElems (List.finRange n.dim) (List.finRange q.dim))
            (kronElems (List.finRange n.dim) (List.finRange q.dim))).map (fun Q =>
              C.mul (C.mul (kronFactor f h c c' P.1.1 P.2.1 (Q.1.1, Q.2.1))
                          (kronFactor g k e e' P.1.2 P.2.2 (Q.1.2, Q.2.2)))
                    (σ P.1 P.2)))
        · exact sumL_map_congr (fun Q _ => by
            rw [kronChoi, kronChoi, kronFactor, kronFactor]
            exact mul_quad_assoc (choi (chanList h) (chanOps h) c c' Q.1.1 Q.2.1)
              (choi (chanList k) (chanOps k) e e' Q.1.2 Q.2.2)
              (choi (chanList f) (chanOps f) Q.1.1 Q.2.1 P.1.1 P.2.1)
              (choi (chanList g) (chanOps g) Q.1.2 Q.2.2 P.1.2 P.2.2) (σ P.1 P.2))
        exact (sumL_map_mul_right (σ P.1 P.2) (kronElems
          (kronElems (List.finRange n.dim) (List.finRange q.dim))
          (kronElems (List.finRange n.dim) (List.finRange q.dim))) (fun Q =>
            C.mul (kronFactor f h c c' P.1.1 P.2.1 (Q.1.1, Q.2.1))
                  (kronFactor g k e e' P.1.2 P.2.2 (Q.1.2, Q.2.2)))).symm ▸
          congrArg (fun z => C.mul z (σ P.1 P.2))
            (sum_choi_factor f h g k c c' e e' P.1.1 P.2.1 P.1.2 P.2.2))
    · exact (prodAct_apply_pairs (f ≫ h) (g ≫ k) σ c c' e e').symm
  section
  -- The two `prodAct` transports are large terms; the default heartbeat budget
  -- is not enough to unify them in one `rewrite` chain.
  set_option maxHeartbeats 1200000
  /-- **`map_comp`**: the tensor of two composites IS the composite of the two
  tensors. The three `finProdFinEquiv` transports peel off against each other
  (`matConj_symm_matConj`), leaving `prodAct_comp` — so this law, like `map_id`,
  is decided entirely at the product grain. -/
  theorem kronArrow_map_comp {m n r p q s : CPM} (f : m ⟶ n) (h : n ⟶ r)
      (g : p ⟶ q) (k : q ⟶ s) :
      kronArrow f g ≫ kronArrow h k = kronArrow (f ≫ h) (g ≫ k) := by
    refine Subtype.ext ?_
    funext ρ
    rw [channel_comp_apply]
    rw [kronArrow_prodAct (M := m) (N := n) (P := p) (Q := q)]
    rw [kronArrow_prodAct (M := n) (N := r) (P := q) (Q := s)]
    rw [matConj_symm_matConj]
    rw [prodAct_comp]
    rw [kronArrow_prodAct (M := m) (N := r) (P := p) (Q := s)]

  end

  /-- **The pointwise tensor of two presheaves**: objects are the tensor cells
  levelwise, arrows are the Kronecker arrows. Both functor laws are the `kronArrow`
  laws above, used levelwise. -/
  noncomputable def tensorFunctor (F G : ℕᵒᵖ ⥤ CPM) : ℕᵒᵖ ⥤ CPM where
    obj n := tensorObj (F.obj n) (G.obj n)
    map f := kronArrow (F.map f) (G.map f)
    map_id n := by
      rw [F.map_id, G.map_id]
      exact kronArrow_map_id (F.obj n) (G.obj n)
    map_comp {_ _ _} f g := by
      rw [F.map_comp, G.map_comp]
      exact (kronArrow_map_comp (F.map f) (F.map g) (G.map f) (G.map g)).symm

  /-- **The tensor is a BIFUNCTOR on `CPM`** — `Functor (CPM × CPM) CPM`, which
  mathlib's product category supplies the structure for at no cost. This is the
  shape the object table's `tensor` clause wants; `tensorFunctor` above is its
  pointwise lift to `[ωᵒᵖ, CPM]`. -/
  noncomputable def tensorBifunctor : CPM × CPM ⥤ CPM where
    obj X := tensorObj X.1 X.2
    map f := kronArrow f.1 f.2
    map_id X := kronArrow_map_id X.1 X.2
    map_comp {_ _ _} f g := (kronArrow_map_comp f.1 g.1 f.2 g.2).symm

  /-- Every level of the tensor of two presheaves is the tensor of their levels. -/
  theorem tensorFunctor_obj (F G : ℕᵒᵖ ⥤ CPM) (n : ℕᵒᵖ) :
      (tensorFunctor F G).obj n = tensorObj (F.obj n) (G.obj n) := rfl

  /-! ## 12. The `trace` clause at the CONSTANT TOWER grain

  THE DECISION (ledger #1417, the campaign's trace blocker, taken because the plan's
  suffix-discard reading does not denote). `trace` denotes at the constant tower
  grain, the same reading plan Q-B chose for `stream`: the level family is
  CONSTANT — one fixed trace space at every level — and the restriction is the
  identity action on it. The level index then carries no information about the
  trace, exactly as the constant tower reading of `stream` leaves the tick to the
  presheaf's arrows; here there is no tick at all, because at this grain nothing
  in the calculus forces the trace to lose a slot per level.

  WHY NOT THE GROWING FAMILY (§4 above, `dimAt`'s `trace` column). Its level `n` is
  the coproduct of the tensor powers up to `n`, so a restriction `a ⟶ b` (`b ≤ a`)
  has to DISCARD the suffix's mass. A discard is not a channel: `Cpm.growContra_not_tp`
  (cpm-lean/Cpm/Graded.lean:367) is the SHAPE of the obstruction — a compression
  `P ρ P` with `Σ K†K = P ≠ I`, and `Tr 0 = 0 ≠ 1` so the zero map is CP and not TP.
  A trace-preserving discard has to RESET the discarded mass somewhere, which is a
  different construction from a restriction and a MODEL CHOICE, not the family's
  own map. This file records the negative and does not prove it (it is the public
  lane's shape, not this claim); what it does NOT do is fake the family with a
  channel that satisfies the functor laws without being the restriction.

  THE BOUND IS A MODEL CHOICE, visible in `traceBound`: the constant tower is the
  trace space at level 1 of the growing family — the empty trace plus the
  one-content trace, `traceDim 1 = 3` — the smallest level in which the empty
  trace and a one-content trace both have room. `knowledge`/`value`'s dimensions
  (§1) are model choices of the same kind. -/

  /-- **The constant tower's trace bound**: level 1 of the growing family. -/
  def traceBound : ℕ := traceDim 1

  /-- The trace's cell: the same at every level. -/
  def traceCell : CPM := ⟨traceBound⟩

  /-- **`trace`: the constant tower** — the fixed trace space with the identity
  restriction, i.e. `constFun` at the bound. This is the brief's "constant-tower
  reading, the same shape as `streamFun`" with the trace's own tick taken to be the
  identity: at this grain the calculus forces no tick, and a non-identity one
  (reset-to-nil) would be a second model choice, so it is not smuggled in. -/
  def traceFun : ℕᵒᵖ ⥤ CPM := constFun traceBound

  /-- Every level of the trace's clause is the trace cell. -/
  theorem traceFun_obj (n : ℕᵒᵖ) : traceFun.obj n = traceCell := rfl

  /-- **The trace's restriction is the identity ACTION** — the property that makes
  any channel on the trace cell a natural transformation out of this clause, i.e.
  what the table's `nil`/`snoc`/`terminate` rows will consume. -/
  theorem traceFun_map_apply {a b : ℕᵒᵖ} (f : a ⟶ b)
      (ρ : Mat (Fin traceBound) (Fin traceBound)) : (traceFun.map f).val ρ = ρ := rfl

  /-- The bound is the growing family's level 1 — so the constant tower stands at a
  named level of the family it replaces. -/
  theorem traceBound_eq : traceBound = traceDim 1 := rfl

  /-! ## 13. `objOf` and `objOfCtx`: the TOTAL object table

  This closes the gap §5 left open. Every one of the ten formers gets a clause, and
  `trace`'s clause is §12's `traceFun`, so `objOf : Dcare.Ty → (ℕᵒᵖ ⥤ CPM)` is
  TOTAL. The `arrow` clause is the Choi carrier as a CONSTANT (§2), and it reads its
  components' dimensions at the INITIAL level: a `constFun` needs one dimension for
  every level, and the only level-dependent clauses would be a growing family, which
  §12 rejects — so on this table the choice is forced. -/

  /-- **THE OBJECT TABLE**: one clause per former of `Dcare.Ty`
  (dcare/lean/Dcare/Syntax.lean:16-27). Every clause is a landed public name or a
  §1-§12 construction over them: `unitFun`/`contentFun`/`knowerFun`/`knowledgeFun`/
  `valueFun` (constants), `streamFun` (§2, the public `towerP`), `traceFun` (§12),
  `laterFun` (§2, the shift), `tensorFunctor` (§11) and `arrowFun` (§2). -/
  noncomputable def objOf : Dcare.Ty → (ℕᵒᵖ ⥤ CPM)
    | .unit => unitFun
    | .content => contentFun
    | .knower => knowerFun
    | .knowledge => knowledgeFun
    | .value => valueFun
    | .stream => streamFun
    | .trace => traceFun
    | .later T => laterFun (objOf T)
    | .tensor A B => tensorFunctor (objOf A) (objOf B)
    | .arrow A B => arrowFun ((objOf A).obj (Opposite.op 0)).dim
        ((objOf B).obj (Opposite.op 0)).dim

  /-- **THE WHOLE TABLE IS LEVEL-UNIFORM**: every clause's cell at level `n` is its
  cell at level `0`. This is what §12's constant-tower decision buys, and it is the
  property every later clause reads (`next`'s delay, the split rules' append):
  under the growing trace family the `trace` column alone would break it. -/
  theorem objOf_obj_succ (T : Dcare.Ty) (n : ℕ) :
      (objOf T).obj (Opposite.op n) = (objOf T).obj (Opposite.op 0) := by
    induction T generalizing n with
    | unit => rfl
    | content => rfl
    | knower => rfl
    | knowledge => rfl
    | value => rfl
    | trace => rfl
    | stream =>
        show streamFun.obj (Opposite.op n) = streamFun.obj (Opposite.op 0)
        rw [streamFun_obj, streamFun_obj]
    | later T ih =>
        show (objOf T).obj (Opposite.op (n + 1)) = (objOf T).obj (Opposite.op 1)
        rw [ih (n + 1), ih 1]
    | tensor A B ihA ihB =>
        show tensorObj ((objOf A).obj (Opposite.op n)) ((objOf B).obj (Opposite.op n))
          = tensorObj ((objOf A).obj (Opposite.op 0)) ((objOf B).obj (Opposite.op 0))
        rw [ihA n, ihB n]
    | arrow A B _ _ => rfl

  /-- The level-free dimension of a type's clause — the table's dimension row. -/
  noncomputable def dimOf (T : Dcare.Ty) : ℕ := ((objOf T).obj (Opposite.op 0)).dim

  /-- **Every level of a clause is the cell of `dimOf`**. -/
  theorem objOf_obj (T : Dcare.Ty) (n : ℕᵒᵖ) : (objOf T).obj n = ⟨dimOf T⟩ := by
    have h : n = Opposite.op n.unop := (Opposite.op_unop n).symm
    rw [h, objOf_obj_succ, dimOf]

  /-- `unit`'s clause is one dimension — the lane's `Typ.unit`. -/
  theorem dimOf_unit : dimOf .unit = 1 := rfl

  /-- `content`'s clause is the two-element basis. -/
  theorem dimOf_content : dimOf .content = 2 := rfl

  /-- `knower`'s clause is content's space; the classical structure is §2's. -/
  theorem dimOf_knower : dimOf .knower = 2 := rfl

  /-- `knowledge`'s clause — a MODEL CHOICE (§1). -/
  theorem dimOf_knowledge : dimOf .knowledge = 2 := rfl

  /-- `value`'s clause — a MODEL CHOICE (§1). -/
  theorem dimOf_value : dimOf .value = 2 := rfl

  /-- `stream`'s clause is the tower's level. -/
  theorem dimOf_stream : dimOf .stream = 2 := rfl

  /-- `trace`'s clause is §12's constant bound. -/
  theorem dimOf_trace : dimOf .trace = traceBound := rfl

  /-- `▷T` has the same cell as `T` — the level index moved, the dimension did not
  (the reading §12's decision puts on the shift). -/
  theorem dimOf_later (T : Dcare.Ty) : dimOf (.later T) = dimOf T := by
    show ((objOf T).obj (Opposite.op 1)).dim = ((objOf T).obj (Opposite.op 0)).dim
    rw [objOf_obj_succ]

  /-- The tensor's clause is the product — the Kronecker's own dimension. -/
  theorem dimOf_tensor (A B : Dcare.Ty) : dimOf (.tensor A B) = dimOf A * dimOf B := rfl

  /-- The arrow's clause is the Choi carrier's index size, `dim B * dim A` — the
  lane's `Typ.hom T U => obj U × obj T` (Cpm/Denote.lean:101). -/
  theorem dimOf_arrow (A B : Dcare.Ty) : dimOf (.arrow A B) = dimOf B * dimOf A := rfl

  /-! ## 14. `objOfCtx`: the context's denotation

  A context is a LINE of hypotheses that the calculus's split rules append and
  re-associate, so its denotation is the iterated tensor: the right-nested
  `tensorFunctor` over the line, the `unit` presheaf exactly at the empty line, and
  the line's last former bare (no trailing unit) so that the singleton context `[T]`
  is `objOf T` — the shape `var` needs. This is the domain of the term table
  (`Companion/Denote.lean`). -/

  /-- **THE CONTEXT TABLE**: the tensor over the line, `unitFun` at the empty line. -/
  noncomputable def objOfCtx : List Dcare.Ty → (ℕᵒᵖ ⥤ CPM)
    | [] => unitFun
    | [T] => objOf T
    | T :: U :: rest => tensorFunctor (objOf T) (objOfCtx (U :: rest))

  /-- The empty context denotes the unit presheaf. -/
  theorem objOfCtx_nil : objOfCtx [] = unitFun := rfl

  /-- A one-hypothesis context denotes that hypothesis's clause — the `var` shape. -/
  theorem objOfCtx_singleton (T : Dcare.Ty) : objOfCtx [T] = objOf T := rfl

  /-- A longer context is the tensor of its head with the rest. -/
  theorem objOfCtx_cons_cons (T U : Dcare.Ty) (rest : List Dcare.Ty) :
      objOfCtx (T :: U :: rest) = tensorFunctor (objOf T) (objOfCtx (U :: rest)) := rfl

end Companion
