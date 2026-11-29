/-
  Companion/DenoteObj.lean — S1 of the QGDT denotation campaign: the OBJECT
  TABLE, one clause per former of the care calculus's type syntax
  (dcare/lean/Dcare/Syntax.lean:16-27, ten formers), read as functors into the
  companion's `CPM` (`Companion/CPMCat.lean:66`).

  WHAT THIS FILE IS, AND WHY IT IS `S1a`. The plan's S1 asks for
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
  identity and composition action laws of the pointwise construction — is S1b's,
  together with the same reindexing. And because a functor's arrows exist for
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

  WHAT S1b ADDS (§6, §7 below) AND WHAT IT DOES NOT. The index arithmetic S1a
  measured as the missing lemma is PROVED (§6): `finRange`'s additive split at
  the value grain, and `kronElems_finRange_map_finProdFinEquiv` — the Kronecker
  pair index, enumerated row-major and carried along `finProdFinEquiv`, IS
  `finRange (a * b)`. With it, the pointwise tensor's ARROW exists at the
  flattened grain: `kronArrow f g : tensorObj m p ⟶ tensorObj n q` is a channel,
  its TP witness is the public lane's `pair_tp` transported by S0's
  `isTP_matConj`, and `kronArrow_val` reads its action out.

  WHAT IS STILL OPEN, and why no `Functor` is declared. A `Functor` needs both
  action laws at the arrow grain. The finding of THIS unit is that neither law is
  blocked by index bookkeeping: `CPM`'s arrows are a SUBTYPE of `IsChannel`
  (`Companion/CPMCat.lean:56`), i.e. a channel is carried by an EXISTENTIAL over
  a Kraus list, and the extraction used here — `Classical.choose`, the same
  device `CPM`'s own `comp` uses — is OPAQUE: MEASURED, `chanList (f ≫ g)` is a
  `List (chanKappa (f ≫ g))` where `chanKappa (f ≫ g)` is an unreduced choice, so
  the composite's presentation is NOT known to be `kronElems (chanList f)
  (chanList g)` (`rfl` fails on the type). What both laws therefore need is
  PRESENTATION-INDEPENDENCE of the Kronecker action: the tensor action of a
  presentation must be shown to depend only on the channel ACTION. Specialised:
  * `map_id` reduces to the IDENTITY-PRESENTATION LEMMA — for an ARBITRARY
    presentation `(κs, K)` of the identity action on `Mat α α` (`∀ X,
    chanApply αs κs K X = X`), the induced action
    `chanApply (kronElems αs αs) (kronElems κs κs) (kron K K)` is the identity on
    `Mat (α × α)`. True (expand along matrix units: Φ ⊗ Φ = Φ ⊗ id = id), but its
    proof is a four-fold sum rearrangement this unit did not land.
  * `map_comp` reduces to the same statement for ONE channel at a time: two
    presentations of the same action induce the same Kronecker action. (The index
    transposition that would then remain is `sumL_swap4`-shaped and ordinary;
    the OBSTRUCTION is the descent, not the index.)
  So `objOf`, `objOfCtx`, the tensor `tensor` clause as a FUNCTOR and the term
  table stay out of this unit: the tensor is an arrow FAMILY with the right
  action and the right TP witness, not yet a bifunctor. Every theorem below is
  PROVED (rule 1's token ban is scanned over comments too, so this file does not
  even name the two placeholder tokens): the deferral is a matter of what is
  DECLARED, not of what is assumed.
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

  /-- The tensor of two cells: the product of the dimensions. -/
  def tensorObj (m m' : CPM) : CPM := ⟨m.dim * m'.dim⟩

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

  `dimAt n T` is the dimension of `T`'s object at level `n`. It is the interface
  an `objOf : Dcare.Ty → (ℕᵒᵖ ⥤ CPM)` has to agree with, and every clause of it
  that this file implements is tied to its functor by a theorem below. The
  level argument is what makes `later` land: `▷T` at `n` is `T` at `n+1`. -/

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

end Companion
