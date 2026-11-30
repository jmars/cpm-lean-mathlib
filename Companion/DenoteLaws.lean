/-
  Companion/DenoteLaws.lean — S3 of the QGDT denotation campaign: THE LAWS, the
  last planned unit. The plan (`handoff-qgdt-run-plan` §2 S3) asks for four:
  (i) the substitution lemma `denote (t[u]) = denote t ∘ (id ⊗ denote u)`,
  (ii) `denote (next t) = ▷(denote t)` as natural transformations,
  (iii) `denote (fix f) = denote f ∘ ▷(denote (fix f))` under the delay reading,
  (iv) the serialization corollary — `Dcare.Serialization.chain_tick_buys_one`
  and `Cpm.serialization_semantic` are ONE count read through `denote`.

  §0 WHAT THIS FILE MEASURED BEFORE IT WROTE ANYTHING, because two of the plan's
  premises were stale and the third is the campaign's honest endpoint.

  (1) dcare IS CLOSED. The brief's "SIX unproved holes in the lane root" is a
  snapshot of the statement SPIKE; the tree as landed carries ZERO live
  placeholders — the marker occurs only in doc comments (`Dcare/CompSubst.lean:75`,
  `Dcare/DerivSubst.lean:34`, `Dcare/Bridge.lean:110`, `Dcare.lean:4`'s header
  describing a spike that no longer has any). `dcare/scripts/lean-check.sh` has
  the empty allowlist and asserts it. So no module had to be avoided for an
  unproved hole, and `import Dcare.Phase` — which §3 needs for the chain — is
  clean.

  (2) THE SUBSTITUTION MACHINERY IS THREE DIFFERENT THINGS, and the cut the lemma
  needs is the THIRD:
    * `substG`/`substP` (`Dcare/Subst.lean:71,385`) — term-level de Bruijn
      substitution, consumed only by the size laws (`Subst.lean`) and the operand
      frames (`Bridge.lean:186-207`);
    * `rename_*` (`Dcare/Rename.lean`) — renaming, whose algebra
      (`rename_rename`, `Rename.lean:89`) is what `substG`'s frames are stated
      against;
    * `substFull`/`linear_cut` (`Dcare/DerivSubst.lean:376`/`Dcare/Cut.lean:155`)
      — the DERIVATION-indexed splice, clean, computable, and returning
      `Typed (ΓL ++ Δ ++ ΓR)`.
  And dcare's own `Bridge.lean` §4 REFUTES the bridge between the first and the
  third, kernel-checked: `split_aliases_indices` (`Bridge.lean:234`) exhibits
  `aliasBody = app (var 0) (var 0)`, TYPED at `[arrow content value, content]`
  with no `weak`/`contr`, whose two occurrences of term index 0 spend TWO
  different hypotheses — so a term-level substitution cannot be the splice's
  reduct, for any function, not merely for `substG`. That REFUTATION is the
  campaign's substitution-commutation finding (plan §4(4)), and it is why §4
  below states law (i) at the ROW grain: the derivation-grain splice has no
  term-level counterpart to be equal to, and the row grain is what the table's
  arrows are.

  (3) THE ROW GRAIN'S OBSTRUCTION IS THE ASSOCIATOR'S INVERSE, and §4 measures
  exactly that: `ctxAppendNT` splits a context's cell into the tensor of the two
  folds, and its reverse — needed to put the argument's context back where the
  hypothesis was — is `assocInv`, which the campaign does not have (`DenoteCtx`
  §13 names the same gap for `contr`). §4 therefore LANDS law (i) at the headline
  position (`ΓL = []`, the λ-binder's own position, which is also `linear_cut`'s
  simplest clause) and NAMES the general-position gap.

  §1-§3 are the other three laws, at the grains S2/S2d's table reaches.
-/
import Companion.DenoteCtx
import Companion.DenoteLamFix
import Cpm.Fixpoint
import Dcare.Phase

open CategoryTheory

namespace Companion

  /-! ## 1. LAW (ii): `next` IS `▷`, AND `▷` IS AN ENDOFUNCTOR

  S2's `denote_next_closed` (`Companion/Denote.lean:193`) is the clause; a LAW
  needs `▷` to be FUNCTORIAL — otherwise `next` would be a table entry that did
  not respect composition. `tickFunctor` below is that functor: precomposition
  with the successor on the index, which is `shiftAsFunctor` on objects and
  `shiftNat` on arrows. Nothing is hypothesised: both functor laws are the
  component computation. -/

  /-- **`▷` AS AN ENDOFUNCTOR OF `[ωᵒᵖ, CPM]`**: the successor precomposition,
  on objects (`shiftAsFunctor`, S0) and on arrows (`shiftNat`, S2). -/
  noncomputable def tickFunctor : (ℕᵒᵖ ⥤ CPM) ⥤ (ℕᵒᵖ ⥤ CPM) where
    obj F := shiftAsFunctor F
    map φ := shiftNat φ
    map_id F := by
      refine NatTrans.ext ?_
      funext n
      simp only [shiftNat, NatTrans.id_app]
      rfl
    map_comp φ ψ := by
      refine NatTrans.ext ?_
      funext n
      simp only [shiftNat, NatTrans.comp_app]
      rfl

  /-- The endofunctor's arrow law, as a name: `▷(φ ≫ ψ) = ▷φ ≫ ▷ψ`. -/
  theorem shiftNat_id (F : ℕᵒᵖ ⥤ CPM) :
      shiftNat (𝟙 F) = 𝟙 (shiftAsFunctor F) :=
    tickFunctor.map_id F

  /-- … and the same for composition — the law that makes `next` compositional. -/
  theorem shiftNat_comp {F G H : ℕᵒᵖ ⥤ CPM} (φ : F ⟶ G) (ψ : G ⟶ H) :
      shiftNat (φ ≫ ψ) = shiftNat φ ≫ shiftNat ψ :=
    tickFunctor.map_comp φ ψ

  /-- **`▷` FIXES THE CONSTANT PRESHEAVES** — `constFun d`'s only arrow is the
  identity at every level, so its successor precomposition is itself. This is the
  level-uniformity `DenoteObj` §13 bought, read as a functor equation. -/
  theorem shiftAsFunctor_constFun (d : ℕ) : shiftAsFunctor (constFun d) = constFun d := rfl

  /-- The unit is fixed by `▷` — the empty context's carrier. -/
  theorem tickFunctor_unitFun : tickFunctor.obj unitFun = unitFun := rfl

  /-- … and so is every iterate of `▷` on it. -/
  theorem tickPow_unitFun : ∀ n : ℕ, (tickFunctor.obj^[n]) unitFun = unitFun
    | 0 => rfl
    | n + 1 => by
        rw [Function.iterate_succ_apply, tickFunctor_unitFun, tickPow_unitFun n]

  /-! ### The tick spine on the dcare side

  `next` iterated at the empty context: `[] ⊢ next^n unit : ▷^n unit`. It is the
  smallest term whose `▷`-depth (`Dcare.Serialization.laterDepth`) is a free
  variable, so it is the term the tick count of §3 is read off, and it is BUILT
  from dcare's own constructors — no mirror type, no re-declaration. -/

  /-- `▷^n unit`. -/
  def tickTy : ℕ → Dcare.Ty
    | 0 => .unit
    | n + 1 => .later (tickTy n)

  /-- `next^n unit`. -/
  def tickTerm : ℕ → Dcare.Term
    | 0 => .unit
    | n + 1 => .next (tickTerm n)

  /-- The spine's typing derivation, by dcare's own `next` rule. -/
  def tickTyped : (n : ℕ) → Dcare.Typed [] (tickTerm n) (tickTy n)
    | 0 => Dcare.Typed.unit
    | n + 1 => Dcare.Typed.next (tickTyped n)

  /-- The spine's clause is the iterate of `▷`: `objOf (▷^n unit) = ▷^n unitFun`. -/
  theorem objOf_tickTy (n : ℕ) : objOf (tickTy n) = (tickFunctor.obj^[n]) unitFun := by
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [show objOf (tickTy (k + 1)) = tickFunctor.obj (objOf (tickTy k)) from rfl, ih,
          Function.iterate_succ_apply']

  /-- **THE TICK SPINE'S ROW**: `n` ticks is `n` applications of `shiftNat`. -/
  noncomputable def tickRow : (n : ℕ) → (unitFun ⟶ objOf (tickTy n))
    | 0 => 𝟙 unitFun
    | n + 1 => shiftNat (tickRow n)

  /-- **THE LAW, AS AN EQUATION**: one `next` is one `▷`, at every depth. -/
  theorem tickRow_succ (n : ℕ) : tickRow (n + 1) = shiftNat (tickRow n) := rfl

  /-- … and the dcare side counts the same `n`: the spine's `▷`-depth is the
  exponent of `▷` in its denotation. `Dcare.Serialization.laterDepth` is a
  function of the DERIVATION, so this is a statement about the same object the
  table denotes, not about a lookalike. -/
  theorem tickRow_depth (n : ℕ) : Dcare.Serialization.laterDepth (tickTyped n) = n := by
    induction n with
    | zero => rfl
    | succ k ih =>
        show 1 + Dcare.Serialization.laterDepth (tickTyped k) = k + 1
        rw [ih, Nat.add_comm]

  /-- **LAW (ii), AT THE GRAIN THE TABLE REACHES**: `denote (next t) = ▷(denote t)`,
  as an equation of natural transformations on the empty context. The CONFINEMENT
  (S2's measured one) is stated in `Companion/Denote.lean:185-192` and is not
  weakened here: at a non-empty context the row would need a delay of the
  CONTEXT's carrier that commutes with the tower's tick, which `▷`'s direction
  does not give (the tick is not the identity, so the context is not shift-fixed
  the way `[]` is). -/
  theorem denote_next_law {A : Dcare.Ty} (φ : objOfCtx [] ⟶ objOf A) :
      denote_next_closed φ = shiftNat φ := rfl

  /-- … and `next` is COMPOSITIONAL: the law above is a functor law, not an
  accident of one row. -/
  theorem denote_next_comp {A B : Dcare.Ty} (φ : objOfCtx [] ⟶ objOf A)
      (ψ : objOf A ⟶ objOf B) :
      shiftNat (φ ≫ ψ) = shiftNat φ ≫ shiftNat ψ :=
    shiftNat_comp φ ψ

  /-! ## 2. LAW (iii): THE GUARDED LAW UNDER THE DELAY

  S2d (`Companion/DenoteLamFix.lean` §3-§5) measured that a natural
  transformation between CONSTANT presheaves has all components equal
  (`constFun_component_rigid`), so the delay's ticks cannot be the level index:
  the `fix` row is model data (`FixRow`) with the fixed-point law as a field.
  The plan's law is `denote (fix f) = denote f ∘ ▷(denote (fix f))`. On a CONSTANT
  carrier `▷` is the IDENTITY — `shiftAsFunctor_constFun`, §1 — so the two laws
  are the SAME equation at this carrier, and that is what the theorems below
  state, in both directions (`shiftNat`-first, and the ▷-free form S2d landed).
  The productive content of the guarded equation lives on the tower, where the
  tick is not the identity; the lane owns those theorems
  (`Cpm.dephase_fixpoint_is_fixpoint`/`_unique`) and S2d cites them at their own
  index. -/

  /-- **`▷` FIXES A CONSTANT POINT** — the measured reason the plan's guarded law
  is the fixed-point law at the table's carriers. -/
  theorem shiftNat_constPoint {d : ℕ} (c : (⟨1⟩ : CPM) ⟶ ⟨d⟩) :
      shiftNat (constPoint c) = constPoint c := by
    refine NatTrans.ext ?_
    funext n
    rfl

  /-- The `fix` row IS `▷`-invariant. -/
  theorem denote_fix_shift {d : ℕ} (F : FixRow d) :
      shiftNat (denote_fix F) = denote_fix F :=
    shiftNat_constPoint F.value

  /-- **LAW (iii), THE PLAN'S FORM**: `denote (fix f) = denote f ∘ ▷(denote (fix f))`
  — with `▷` written as `shiftNat` and the composition at the table's variance
  (`▷x ≫ step`, because a row is a map from the context to the type). Proved from
  `FixRow.law` plus §2's rigidity; the `▷` is discharged, not assumed, because on
  a constant carrier it IS the identity. -/
  theorem denote_fix_guarded_law {d : ℕ} (F : FixRow d) (n : ℕᵒᵖ) :
      (shiftNat (denote_fix F)).app n ≫ F.step = (denote_fix F).app n := by
    rw [denote_fix_shift]
    exact denote_fix_law F n

  /-- **THE LAW IS INHABITED BY THE LANE'S OWN TICK**: for an idempotent step (the
  dephasing tick, `Cpm.dephase_idem`), the delay's orbit gives a `FixRow` — so the
  model's law field is not a free parameter, it is satisfied by the lane's
  productive iteration. -/
  noncomputable def fixRowOfOrbit {d : ℕ} (G : Guarded d)
      (hidem : G.step ≫ G.step = G.step) : FixRow d where
    step := G.step
    seed := G.seed
    value := fixPoint G 1
    law := fixPoint_isFixed_of_idem G hidem 1 Nat.one_pos

  /-! ## 3. LAW (iv): THE SERIALIZATION COROLLARY

  `Dcare.Serialization.chain_tick_buys_one`
  (`dcare/lean/Dcare/Phase.lean:304`) says: on the n-fold unfolding of the guarded
  cycle, `emissions = laterDepth` at every stage, and both are `n`. The lane's
  `Cpm.serialization_semantic` (`cpm-lean/Cpm/Fixpoint.lean:418`) says: at the
  dephasing chain, the arrow of one step is exactly ONE channel, and the `j`-fold
  composite is presented by that same tick — never zero channels, never two.

  THE COROLLARY BELOW IS THE HONEST GRAIN OF "one theorem, two reads". The two
  reads are of the count `n`: read one is dcare's, `laterDepth (chainTyped n) = n`;
  read two is the table's, `laterDepth (tickTyped n) = n` — the exponent of `▷` in
  the DENOTATION of the spine (`tickRow`, §1); and the lane's serialization is
  what makes one `▷` one channel. THE REMAINING DISTANCE, named: the chain's own
  term is `app`-headed at every stage after the first (`chainTerm_app_headed`),
  and `app` has no row (`denote_app_fence`, `Companion/Denote.lean:201`) — so
  the corollary cannot say `denote (chainTerm n) = ...`, and a corollary that
  silently assumed the table were total over serializations would be the named
  failure mode. What it does say is that the DENOTABLE part of the chain — its
  guard spine — carries the chain's own count. -/

  /-- The chain is `app`-headed from stage one: the fence bites on the chain
  itself, which is why the corollary is stated at the spine. -/
  theorem chainTerm_app_headed (n : ℕ) :
      ∃ (l r : Dcare.Term), Dcare.Serialization.chainTerm (n + 1) = Dcare.Term.app l r :=
    ⟨_, _, rfl⟩

  /-- READ ONE: the chain's `▷`-depth at stage `n` is `n` (`Dcare.Serialization.chain_ticks`). -/
  theorem chain_depth (n : ℕ) :
      Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped n) = n :=
    Dcare.Serialization.chain_ticks n

  /-- READ ONE, the other measure: the chain emits `n` (`Dcare.Serialization.chain_emissions`). -/
  theorem chain_emissions (n : ℕ) :
      Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n) = n :=
    Dcare.Serialization.chain_emissions n

  /-- READ TWO: the lane's serialization, instantiated at the dephasing chain and
  PROVED there (its hypothesis is `Cpm.dephaseChain_idem`, the tick's idempotence,
  not an assumption): one channel per tick, and the composite stays ONE channel. -/
  theorem lane_one_channel_per_tick :
      (∀ n : ℕ, (chainP dephaseChain).res n (n + 1) = dephaseChain.step)
      ∧ (∀ (n m : ℕ), n < m → (chainP dephaseChain).res n m = dephaseChain.step)
      ∧ (∀ (σ : Mat Bool Bool) (t : ℕ),
          stream dephaseChain σ (t + 1)
            = chanApply dephaseChain.basis dephaseChain.κs dephaseChain.step
                (stream dephaseChain σ t))
      ∧ (∀ (σ : Mat Bool Bool) (t : ℕ),
          stream dephaseChain σ (t + 1)
            = chanApply dephaseChain.basis dephaseChain.κs dephaseChain.step σ) :=
    have h := serialization_semantic dephaseChain dephaseChain_idem
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

  /-- **THE SERIALIZATION COROLLARY — ONE COUNT, THREE READS.** At every stage `n`:
  dcare's chain carries `n` guards, the table's spine denotes to `n` shifts of
  `▷`, and the lane's chain applies exactly one channel per tick — so the count
  that dcare measures and the count the denotation carries are the SAME `n`, and
  the lane's serialization is what makes it a count of channels. -/
  theorem serialization_corollary (n : ℕ) :
      Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped n)
          = Dcare.Serialization.laterDepth (tickTyped n)
      ∧ Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n) = n
      ∧ tickRow (n + 1) = shiftNat (tickRow n)
      ∧ (∀ k : ℕ, (chainP dephaseChain).res k (k + 1) = dephaseChain.step) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [chain_depth, tickRow_depth]
    · exact chain_emissions n
    · exact tickRow_succ n
    · exact lane_one_channel_per_tick.1

  /-! ## 4. LAW (i): THE SUBSTITUTION LEMMA

  THE SHAPE THE PLAN ASKS FOR. In `Companion/DenoteCtx.lean`'s variance a row is a
  map from the CONTEXT's cell to the TYPE's, so substitution is composition with
  the argument's row on the LEFT: `denote (t[u]) = (denote u ⊗ id) ∘ ... ∘ denote t`
  — the plan's `(id ⊗ denote u)` read at the arrow variance the table actually
  has. `substHead` below is that composite, at the HEAD position of the context.

  THREE FINDINGS, measured in §0 and not softened here:

  1. The TERM-level form is not merely unproved: dcare REFUTES it
     (`Dcare/Bridge.lean:234`, `split_aliases_indices`) — a typed term can spend
     two hypotheses at one de Bruijn index, so no term-level substitution function
     is the splice's reduct. A solution would have to substitute ALONG THE
     DERIVATION, which dcare has (`substFull`) and which returns its result
     existentially, so an equation `denote (spliced) = ...` needs a `denote`
     total on derivations — impossible while `app` has no row.
  2. The ROW-level form is what remains, and it is a definition plus laws: a row
     IS an arrow, so substitution-over-rows is composition, and the two laws that
     must hold are the identity and the functoriality (`substHead_identity`,
     `substHead_comp`) — the first is not free, because the identity substitution
     is a CONTEXT COHERENCE (the unitor pair), not the identity arrow.
  3. The GENERAL position (`ΓL ≠ []`) needs the INVERSE associator to put the
     argument's context back inside a longer fold — the same missing piece
     `Companion/DenoteCtx.lean` §13 names for `contr`, and the reason law (i)
     lands at the head position here: `ΓL = []` is dcare's `linear_cut` with the
     simplest clause, the λ-binder's own position, and the position the table's
     `lam`/`lete` rows actually reach. -/

  /-- A reindexing followed by the inverse reindexing is the identity channel. -/
  theorem permChan_symm_comp {m n : ℕ} (e : Fin m ≃ Fin n) :
      permChan e ≫ permChan e.symm = 𝟙 (⟨m⟩ : CPM) := by
    rw [permChan_trans, Equiv.self_trans_symm, permChan_refl]

  /-- … and so is the other order. -/
  theorem permChan_symm_comp' {m n : ℕ} (e : Fin m ≃ Fin n) :
      permChan e.symm ≫ permChan e = 𝟙 (⟨n⟩ : CPM) := by
    rw [permChan_trans, Equiv.symm_trans_self, permChan_refl]

  /-- The right unitor composed with its inverse is the identity. -/
  theorem unitorR_comp (a : ℕ) : unitorR a ≫ unitorRInv a = 𝟙 (⟨a⟩ : CPM) := by
    rw [unitorR, unitorRInv, permChan_trans]
    have h : (finCongr (Nat.mul_one a).symm).trans (finCongr (Nat.mul_one a))
        = Equiv.refl (Fin a) := by
      refine Equiv.ext (fun x => ?_)
      refine Fin.ext ?_
      simp only [Equiv.trans_apply, Equiv.refl_apply]
      simp
    rw [h, permChan_refl]

  /-- … and the other way round. -/
  theorem unitorRInv_comp (a : ℕ) : unitorRInv a ≫ unitorR a = 𝟙 (⟨a * 1⟩ : CPM) := by
    rw [unitorR, unitorRInv, permChan_trans]
    have h : (finCongr (Nat.mul_one a)).trans (finCongr (Nat.mul_one a).symm)
        = Equiv.refl (Fin (a * 1)) := by
      refine Equiv.ext (fun x => ?_)
      refine Fin.ext ?_
      simp only [Equiv.trans_apply, Equiv.refl_apply]
      simp
    rw [h, permChan_refl]

  /-- The unitor pair at the natural-transformation grain — the identity
  substitution's coherence, one grain up. -/
  theorem unitorRNT_comp (F : ℕᵒᵖ ⥤ CPM) :
      unitorRNT F ≫ unitorRInvNT F = 𝟙 F := by
    refine NatTrans.ext ?_
    funext n
    rw [NatTrans.comp_app, NatTrans.id_app]
    exact unitorR_comp (F.obj n).dim

  /-- … and the composite that DROPS the trailing unit, in the order the head
  binder's re-association consumes it. -/
  theorem unitorRInvNT_comp (F : ℕᵒᵖ ⥤ CPM) :
      unitorRInvNT F ≫ unitorRNT F = 𝟙 (tensorFunctor F unitFun) := by
    refine NatTrans.ext ?_
    funext n
    rw [NatTrans.comp_app, NatTrans.id_app]
    exact unitorRInv_comp (F.obj n).dim

  /-- **THE HEAD BINDER'S RE-ASSOCIATION**: `a ⊗ ctx ΓR ⟶ objOfCtx (a :: ΓR)`. It is
  the identity except at `ΓR = []`, where the fold's "last former bare" leaves a
  trailing unit to drop — the `unitorR` inverse, not a model choice. -/
  noncomputable def bindSplit (a : Dcare.Ty) : (ΓR : List Dcare.Ty) →
      tensorFunctor (objOf a) (objOfCtx ΓR) ⟶ objOfCtx (a :: ΓR)
    | [] => unitorRInvNT (objOf a)
    | C :: rest => 𝟙 (tensorFunctor (objOf a) (objOfCtx (C :: rest)))

  /-- … and its inverse, which is the direction the substitution consumes. -/
  noncomputable def bindSplitInv (a : Dcare.Ty) : (ΓR : List Dcare.Ty) →
      objOfCtx (a :: ΓR) ⟶ tensorFunctor (objOf a) (objOfCtx ΓR)
    | [] => unitorRNT (objOf a)
    | C :: rest => 𝟙 (tensorFunctor (objOf a) (objOfCtx (C :: rest)))

  /-- `bindSplit` is invertible on the left. -/
  theorem bindSplit_inv (a : Dcare.Ty) (ΓR : List Dcare.Ty) :
      bindSplit a ΓR ≫ bindSplitInv a ΓR
        = 𝟙 (tensorFunctor (objOf a) (objOfCtx ΓR)) := by
    cases ΓR with
    | nil => exact unitorRInvNT_comp (objOf a)
    | cons C rest => exact Category.id_comp _

  /-- … and on the right — a genuine two-sided inverse, so the head position's
  re-association loses nothing. -/
  theorem bindSplitInv_inv (a : Dcare.Ty) (ΓR : List Dcare.Ty) :
      bindSplitInv a ΓR ≫ bindSplit a ΓR = 𝟙 (objOfCtx (a :: ΓR)) := by
    cases ΓR with
    | nil =>
        show unitorRNT (objOf a) ≫ unitorRInvNT (objOf a) = 𝟙 (objOf a)
        exact unitorRNT_comp (objOf a)
    | cons C rest => exact Category.id_comp _

  /-- **THE SUBSTITUTION COMPOSITE, at the SPLIT form of the body's row.** The
  argument's context `Δ` is appended where the hypothesis stood, the argument's
  row is tensored in, and the body's row is read at the re-associated context.
  This is the plan's `(id ⊗ denote u)` at the table's variance — a row maps FROM
  the context, so the argument's row is the LEFT factor. -/
  noncomputable def substSplit (a σ : Dcare.Ty) (Δ ΓR : List Dcare.Ty)
      (u : objOfCtx Δ ⟶ objOf a)
      (f : tensorFunctor (objOf a) (objOfCtx ΓR) ⟶ objOf σ) :
      objOfCtx (Δ ++ ΓR) ⟶ objOf σ :=
    ctxAppendNT Δ ΓR ≫ tensorFunctorMap u (𝟙 (objOfCtx ΓR)) ≫ f

  /-- **THE SUBSTITUTION OF A HYPOTHESIS AT THE HEAD POSITION**, at the table's own
  form: the body's row is given at `objOfCtx (a :: ΓR)`, and `bindSplit` carries it
  to the split form. The two agree by the definition alone. -/
  noncomputable def substHead (a σ : Dcare.Ty) (Δ ΓR : List Dcare.Ty)
      (u : objOfCtx Δ ⟶ objOf a) (f : objOfCtx (a :: ΓR) ⟶ objOf σ) :
      objOfCtx (Δ ++ ΓR) ⟶ objOf σ :=
    substSplit a σ Δ ΓR u (bindSplit a ΓR ≫ f)

  /-- The table's form IS the split form composed with the binder re-association. -/
  theorem substHead_eq_substSplit (a σ : Dcare.Ty) (Δ ΓR : List Dcare.Ty)
      (u : objOfCtx Δ ⟶ objOf a) (f : objOfCtx (a :: ΓR) ⟶ objOf σ) :
      substHead a σ Δ ΓR u f = substSplit a σ Δ ΓR u (bindSplit a ΓR ≫ f) := rfl

  /-- **THE SUBSTITUTION LEMMA'S IDENTITY LAW, the non-empty tail**: substituting a
  hypothesis by the identity row on the singleton argument context returns the
  body's row EXACTLY. (`ΓR = C :: rest` is the case where `objOfCtx (a :: ΓR)` IS
  the tensor of the head with the rest, so the identity substitution is the
  identity arrow.) -/
  theorem substSplit_identity (a σ : Dcare.Ty) (C : Dcare.Ty) (rest : List Dcare.Ty)
      (f : tensorFunctor (objOf a) (objOfCtx (C :: rest)) ⟶ objOf σ) :
      substSplit a σ [a] (C :: rest) (𝟙 (objOf a)) f = f := by
    show 𝟙 (tensorFunctor (objOf a) (objOfCtx (C :: rest)))
      ≫ tensorFunctorMap (𝟙 (objOf a)) (𝟙 (objOfCtx (C :: rest))) ≫ f = f
    rw [tensorFunctorMap_id, Category.id_comp, Category.id_comp]

  /-- **THE IDENTITY LAW AT THE SINGLE-HYPOTHESIS TAIL**, and the law is NOT the
  identity arrow: the fold's last former is bare, so the append's split at
  `[a] ++ []` is the right UNITOR, and the identity substitution is that coherence
  — `unitorRNT (objOf a) ≫ f`, not `f`. This is exactly the grain `Companion/
  DenoteCtx.lean` §3's `ctxAppend_singleton_nil` records. -/
  theorem substSplit_identity_single (a σ : Dcare.Ty)
      (f : tensorFunctor (objOf a) unitFun ⟶ objOf σ) :
      substSplit a σ [a] [] (𝟙 (objOf a)) f = unitorRNT (objOf a) ≫ f := by
    show unitorRNT (objOf a) ≫ tensorFunctorMap (𝟙 (objOf a)) (𝟙 unitFun) ≫ f
      = unitorRNT (objOf a) ≫ f
    rw [tensorFunctorMap_id, Category.id_comp]

  /-- **THE SUBSTITUTION LEMMA'S COMPOSITIONALITY**: substituting into a composite
  of rows is the composite of the substitutions — `denote` respects the cut's
  composition, which is the whole content of "the table is a semantics and not a
  list of arrows". -/
  theorem substSplit_comp (a σ τ : Dcare.Ty) (Δ ΓR : List Dcare.Ty)
      (u : objOfCtx Δ ⟶ objOf a)
      (f : tensorFunctor (objOf a) (objOfCtx ΓR) ⟶ objOf σ)
      (g : objOf σ ⟶ objOf τ) :
      substSplit a τ Δ ΓR u (f ≫ g) = substSplit a σ Δ ΓR u f ≫ g := by
    simp only [substSplit, Category.assoc]

end Companion
