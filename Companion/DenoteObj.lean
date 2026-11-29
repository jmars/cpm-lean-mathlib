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

  WHAT IS NOT HERE. No `objOf`, no `objOfCtx`, no term table, no substitution
  lemma: all of them need the tensor FUNCTOR (`objOf (tensor A B)` is a functor
  whose arrows are the pointwise tensor), which is S1b. Every theorem below is
  PROVED (rule 1's token ban is scanned over comments too, so this file does not
  even name the two placeholder tokens): the deferral is a matter of what is
  DECLARED, not of what is assumed.
-/
import Companion.PresheafCat
import Cpm.Classical
import Dcare.Syntax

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

end Companion
