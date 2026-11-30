/-
  Companion/DenoteCone.lean — S7 of the QGDT denotation campaign: THE TICK AS A
  NATURAL TRANSFORMATION, and `fix`'s universal property at the grain it has.

  S3 (`Companion/DenoteLaws.lean` §2) landed the guarded law
  `(shiftNat x).app n ≫ step = x.app n` on a CONSTANT carrier, where `▷` is the
  identity (`shiftAsFunctor_constFun`), so the law and the fixed-point law were
  the SAME equation. This file builds the delay's tick at the ENDOFUNCTOR level,
  state the cone the plan's §2 S4 asks for (`fix : (▷X ⟶ X) → (1 ⟶ X)`), proves
  what uniqueness actually needs, and recovers S3's law as the cone's constant
  specialisation.

  §0 THE DIRECTION (plan risk R6), WITH THE EVIDENCE — stated first because the
  campaign calls it correctness-critical.

  THE TWO `▷`'s IN THE TREE, and they are not the same operator:
  * S0's `shiftAsFunctor F = omegaSucc ⋙ F` (`PresheafCat.lean:285`) — so
    `(▷F).obj n = F.obj (n+1)` (`toFunctor_shiftP_obj`, `laterFun_obj`). The
    object at a level is the object one level LATER. This is the only endofunctor
    on `[ωᵒᵖ, CPM]` the tree has, and it is the one S3's `tickFunctor` iterates.
  * the lane's DELAY (`Cpm/Fixpoint.lean:283-291`): `guardStep` reads the tick
    ONE TICK BACK — `(t+1)` is `step` applied to the value at `t`, with the seed
    fixed at `0`. Its time axis is the chain's, not the index's: S2d measured
    that a level-varying state family is no arrow of `[ωᵒᵖ, CPM]` at all
    (`constFun_component_rigid`, `DenoteLamFix.lean:271`).

  THE DIRECTION CHOSEN HERE: a tick is an arrow `▷X ⟶ X`, i.e. a component
  `X(n+1) ⟶ X(n)` at every level — `tickFunctor X ⟶ X`, NOT `X ⟶ ▷X`. Four
  pieces of evidence, in the tree:

  (1) THE TYPE OF THE STEP IN THE LANDED LAW. S3's `denote_fix_guarded_law` is
      `(shiftNat x).app n ≫ step = x.app n`; a row `x` is a map FROM the context,
      so the step is consumed on its RIGHT and must be `X(n+1) ⟶ X(n)`. The
      plan's own §2 S4 writes the same: `fix : (▷X ⟶ X) → (1 ⟶ X)`.
  (2) IT IS CONSTRUCTIBLE FROM `X` ALONE in that direction and only in that
      direction: `tickOf X` below takes the component at `n` to be `X`'s own
      one-tick index action (`X.map` of `n ≤ n+1`), and its naturality square is
      an equality of two composites of the SAME two index arrows, hence closed by
      `Subsingleton.elim` — no hypothesis, for EVERY `X`. The opposite direction
      (`X ⟶ ▷X`, a "promotion") is data: nothing in `X` selects a component
      `X(n) ⟶ X(n+1)`; at a constant carrier both directions collapse to the
      identity (`tickOf_constFun`), which is exactly why S3's law collapsed
      there.
  (3) THE LANE'S OWN TICK IS THAT COMPONENT. `chainP C`'s one-tick restriction
      IS the chain's tick (`serialization_semantic`, and
      `lane_one_channel_per_tick` in S3); for the tower the same equation is
      `towerP_res_tick`/`levChan_towerP_tick` below: the Kraus list of the level
      arrow `n ⟶ n+1` is `dephaseChain.step`. So the campaign's cone property
      ("the one-tick restriction IS the tick", `Cpm/Fixpoint.lean` §0(ii),
      `colim_unique`) is this arrow.
  (4) THE ORDER OF COMPOSITION IS FIXED BY THE LANE'S OWN READING: with
      `▷X(n) = X(n+1)`, `x = ▷x ≫ tick` reads `x(n) = tick(x(n+1))` — the value
      at a level is the tick applied to the value ONE LEVEL LATER, which is
      `guardStep`'s "the tail applies the tick to the input one tick back" read
      through the successor shift (`DenoteLamFix.lean` §0 says the same from the
      other end). The brief's `F(t) ⟶ F(succ t)` shape is the same recursion with
      the arrow on the other side of the equation; it is NOT a natural
      transformation out of `X` (that is (2)), and writing the equation with it
      would put the tick at type `X ⟶ ▷X` and the point at the wrong side.

  WHAT THIS FILE THEREFORE PROVES, AND WHAT IT REFUTES (§2, §3):
  * the tick `tickOf X : tickFunctor X ⟶ X` is canonical for every `X`, and it
    is NATURAL in `X` (`tickOf_natural`, an endofunctor transformation
    `tickFunctor ⟶ 𝟭`); the one-tick stability is `delay_law_shift` (the k-fold
    iterate was NOT built — no `tickPow`/`delay_law_iterate` exists here);
  * with the canonical tick, EVERY global point of `X` solves the delay equation
    (`delaySolution_of_point`) — existence is free, and the equation adds no
    constraint at all; consequently `fix` exists as a function of the tick only
    when the carrier has at most one point (`delaySolution_unique_iff`),
  * and that hypothesis is FALSE at a carrier the table uses: `constFun 2` has
    two distinct points (`prepPoint_ne`), so it has two distinct solutions
    (`delay_not_unique`) and `fix` does not exist there (`no_fix_of_constTwo`).
    THAT is S4's falsifier (a) as a theorem, generalised: it is not that the
    identity step is a bad example, it is that the canonical tick makes the delay
    equation a tautology. The hypothesis uniqueness needs is named exactly:
    `Subsingleton (unitFun ⟶ X)` (`delaySolution_unique_of_subsingleton` covers a
    general tick with it).
  * S2d's `FixRow` IS this cone's data at the constant grain, and S3's
    `denote_fix_guarded_law` is the cone's law there
    (`fixRow_iff_delaySolution`, `cone_recovers_guarded_law`) — the recovery the
    brief asks for, as an `Iff`, not a re-proof.
-/
import Companion.DenoteLaws

open CategoryTheory

set_option linter.unusedSimpArgs false

namespace Companion

  /-! ## 1. The tick, at the endofunctor level

  `tickArrow n` is the one-tick index arrow `n+1 ⟶ n`; `tickOf X` reads it
  through `X`'s own action. Nothing is hypothesised: a functor from `ωᵒᵖ` HAS a
  last-index arrow at every level, and its components are automatically natural
  because `ωᵒᵖ` is thin. -/

  /-- The one-tick index arrow `n+1 ⟶ n` in `ωᵒᵖ` (i.e. `n ≤ n+1`). -/
  def tickArrow (n : ℕᵒᵖ) : omegaSucc.obj n ⟶ n :=
    (homOfLE (Nat.le_succ n.unop)).op

  /-- **THE DELAY'S TICK, FOR EVERY `X`**: the component at `n` is `X`'s own
  one-tick action `X(n+1) ⟶ X(n)`. This is the arrow `guardStep` reads — the
  value one level later, consumed at the level (`§0`, evidence 2 and 4). -/
  noncomputable def tickOf (X : ℕᵒᵖ ⥤ CPM) : shiftAsFunctor X ⟶ X where
    app n := X.map (tickArrow n)
    naturality {a b} f := by
      show X.map (omegaSucc.map f) ≫ X.map (tickArrow b)
        = X.map (tickArrow a) ≫ X.map f
      rw [← X.map_comp, ← X.map_comp]
      exact congrArg X.map (Subsingleton.elim _ _)

  /-- The tick's component, written out: `X`'s action at the one-tick arrow. -/
  theorem tickOf_app (X : ℕᵒᵖ ⥤ CPM) (n : ℕᵒᵖ) :
      (tickOf X).app n = X.map (tickArrow n) := rfl

  /-- **ON A CONSTANT CARRIER THE DELAY'S TICK IS THE IDENTITY** — S3's measured
  collapse (`shiftAsFunctor_constFun`) read at the tick's own grain, and the
  reason the opposite direction buys nothing there either. -/
  theorem tickOf_constFun (d : ℕ) : tickOf (constFun d) = 𝟙 (constFun d) := rfl

  /-- **THE LANE'S TICK IS THIS COMPONENT, at the constant tower**: the tower's
  restriction at the one-tick arrow is the dephasing step — the same Kraus list
  `lane_one_channel_per_tick` (S3) proves is one channel per tick. -/
  theorem towerP_res_tick (n : Nat) : towerP.res n (n + 1) = dephaseChain.step := by
    show towerRes n (n + 1) = dephaseChain.step
    rw [towerRes_off (by omega)]
    rfl

  /-- … and at the ACTION grain, which is the grain `tickOf`'s components live
  at: the level channel `n+1 → n` of the tower is `dephaseChain.step`'s action.
  (`toFunctor` reads that action through the level bijection; the statement here
  is the presheaf-grain form, the `matConj` transport being `toFunctor`'s own.) -/
  theorem levChan_towerP_tick (n : Nat) :
      levChan towerP n (n + 1) = fun ρ => chanApply bitAs bitAs dephaseChain.step ρ := by
    rw [levChan, towerP_res_tick]
    rfl

  /-- **THE TICK IS NATURAL IN THE CARRIER**: `tickOf` is a natural
  transformation `tickFunctor ⟶ 𝟭` of endofunctors of `[ωᵒᵖ, CPM]`. This is the
  endofunctor-level statement the campaign asked for: the tick is not a family of
  unrelated level maps but a map of the shift, so a row's own naturality
  transports it (`φ ∘ tick = tick ∘ ▷φ`). -/
  theorem tickOf_natural {X Y : ℕᵒᵖ ⥤ CPM} (φ : X ⟶ Y) :
      shiftNat φ ≫ tickOf Y = tickOf X ≫ φ := by
    refine NatTrans.ext ?_
    funext n
    show φ.app (omegaSucc.obj n) ≫ Y.map (tickArrow n)
      = X.map (tickArrow n) ≫ φ.app n
    exact (φ.naturality (tickArrow n)).symm

  /-- **THE DELAY'S EQUATION IS STABLE UNDER `▷`** — which is what makes it an
  endofunctor-level law and not one equation: shifting the whole equation one
  tick up gives the SAME equation with the tick shifted (`shiftNat_comp` is the
  endofunctor's arrow law, S3's `shiftNat_comp`). -/
  theorem delay_law_shift {X : ℕᵒᵖ ⥤ CPM} (t : shiftAsFunctor X ⟶ X)
      {x : unitFun ⟶ X} (h : x = shiftNat x ≫ t) :
      shiftNat x = shiftNat (shiftNat x) ≫ shiftNat t :=
    ((congrArg shiftNat h.symm).symm).trans (shiftNat_comp _ _)

  /-! ## 2. The cone: a tick algebra, its induced point, and what uniqueness needs

  The plan's §2 S4 shape, `fix : (▷X ⟶ X) → (1 ⟶ X)`, at the grain the table
  reaches: a tick ALGEBRA is an object together with a tick `▷X ⟶ X`; a solution
  is a global point satisfying the delay equation; `fixOf` is the induced point,
  and it is a function of the UNIQUENESS PROOF — which is the honest form,
  because the theorems below show that at the canonical tick there is nothing
  else to be a function of. -/

  /-- **A tick algebra**: an object of `[ωᵒᵖ, CPM]` with a tick `▷X ⟶ X` — the
  plan's `(▷X ⟶ X)` as a structure. -/
  structure TickAlgebra where
    /-- The carrier. -/
    X : ℕᵒᵖ ⥤ CPM
    /-- The tick, at the delay's direction (§0). -/
    tick : shiftAsFunctor X ⟶ X

  /-- **Every stream-shaped functor is a tick algebra**, with no choice made: the
  canonical tick of §1. -/
  noncomputable def canonicalTick (X : ℕᵒᵖ ⥤ CPM) : TickAlgebra :=
    ⟨X, tickOf X⟩

  /-- **The delay's equation**: `x = ▷x ≫ tick`, at the table's variance. -/
  def IsDelaySolution (A : TickAlgebra) (x : unitFun ⟶ A.X) : Prop :=
    x = shiftNat x ≫ A.tick

  /-- **`fix`'s existence as a property**, in the plan's shape: a unique state. -/
  def IsDelayFix (A : TickAlgebra) : Prop := ∃! x : unitFun ⟶ A.X, IsDelaySolution A x

  /-- **THE INDUCED POINT**: `fix` read off a uniqueness proof. There is no other
  way to make it a function of the tick (§3). -/
  noncomputable def fixOf (A : TickAlgebra) (h : IsDelayFix A) : unitFun ⟶ A.X :=
    h.choose

  /-- The induced point IS a solution. -/
  theorem fixOf_isSolution (A : TickAlgebra) (h : IsDelayFix A) :
      IsDelaySolution A (fixOf A h) :=
    h.choose_spec.1

  /-- … and it is the ONLY one (`fix`'s universal property as an eliminator). -/
  theorem fixOf_unique (A : TickAlgebra) (h : IsDelayFix A) (y : unitFun ⟶ A.X)
      (hy : IsDelaySolution A y) : y = fixOf A h :=
    h.choose_spec.2 y hy

  /-- **EVERY POINT SOLVES THE CANONICAL EQUATION.** The proof is `x`'s own
  naturality at the one-tick arrow: the delay's tick IS the restriction, so the
  equation `x = ▷x ≫ tick` is a tautology for every global point, whatever `X`
  is. This is S4's falsifier (a) in its general form — the problem is not the
  identity step, it is the tick. -/
  theorem delaySolution_of_point (X : ℕᵒᵖ ⥤ CPM) (x : unitFun ⟶ X) :
      IsDelaySolution (canonicalTick X) x := by
    refine NatTrans.ext ?_
    funext n
    have hmap : unitFun.map (tickArrow n) = 𝟙 (unitFun.obj n) := rfl
    have h := x.naturality (tickArrow n)
    simp only [hmap, Category.id_comp] at h
    show x.app n = (shiftNat x).app n ≫ X.map (tickArrow n)
    rw [show (shiftNat x).app n = x.app (omegaSucc.obj n) from rfl]
    exact h

  /-- **WHICH HYPOTHESIS UNIQUENESS NEEDS, EXACTLY**: at the canonical tick the
  solution set IS the point set, so uniqueness holds if and only if the carrier
  has at most one global point. Nothing weaker, and nothing about the tick's
  shape (idempotence included) enters. -/
  theorem delaySolution_unique_iff (X : ℕᵒᵖ ⥤ CPM) :
      (∀ x y : unitFun ⟶ X, IsDelaySolution (canonicalTick X) x →
        IsDelaySolution (canonicalTick X) y → x = y)
        ↔ Subsingleton (unitFun ⟶ X) := by
    constructor
    · intro h
      exact ⟨fun x y => h x y (delaySolution_of_point X x) (delaySolution_of_point X y)⟩
    · intro h x y _ _
      exact Subsingleton.elim x y

  /-- The named hypothesis, for a GENERAL tick algebra (not only the canonical
  one): a carrier with at most one global point has at most one solution. -/
  theorem delaySolution_unique_of_subsingleton (A : TickAlgebra)
      [Subsingleton (unitFun ⟶ A.X)] :
      ∀ x y : unitFun ⟶ A.X, IsDelaySolution A x → IsDelaySolution A y → x = y :=
    fun x y _ _ => Subsingleton.elim x y

  /-! ### 3. The hypothesis is FALSE at a carrier the table uses

  A point of `⟨2⟩` is a state; `prepPoint 0` and `prepPoint 1` are the two basis
  preparations, distinct because their actions on the one-dimensional matrix
  differ in entry `(0,0)`. So `delaySolution_unique_iff`'s hypothesis fails at
  `constFun 2`, and with it the plan's `fix` — at a CONSTANT carrier, which is
  every carrier the term table uses. -/

  /-- The pure state `|i⟩⟨i|` as a one-op Kraus list `⟨1⟩ ⟶ ⟨2⟩`. -/
  def prepOp (i : Fin 2) : Unit → Mat (Fin 2) (Fin 1) :=
    fun _ p _ => if p = i then C.one else C.zero

  /-- Each preparation is trace-preserving: the `1×1` TP sum is the identity. -/
  theorem prepOp_tp (i : Fin 2) : IsTP (List.finRange 2) [()] (prepOp i) := by
    simp only [IsTP]
    funext a a'
    fin_cases a
    fin_cases a'
    fin_cases i
    all_goals
      simp [tpSum, prepOp, List.finRange, matId, sumL_cons, sumL_nil,
        C.conj_one, C.conj_zero, C.mul_one, C.mul_zero, C.one_mul, C.zero_mul,
        C.add_zero, C.zero_add]

  /-- The preparation, as an ARROW of `CPM`: a point of `⟨2⟩`. -/
  def prepPoint (i : Fin 2) : (⟨1⟩ : CPM) ⟶ ⟨2⟩ :=
    ⟨fun ρ => chanApply (List.finRange 1) [()] (prepOp i) ρ,
      ⟨Unit, [()], prepOp i, fun _ => rfl, prepOp_tp i⟩⟩

  /-- **The two preparations are DISTINCT points of `⟨2⟩`** — the witness the
  hypothesis's failure needs. -/
  theorem prepPoint_ne : prepPoint 0 ≠ prepPoint 1 := by
    intro h
    have h1 := congrFun (congrArg (fun f => f.val) h) (fun _ _ => C.one)
    have h2 := congrFun (congrFun h1 0) 0
    revert h2
    simp [prepPoint, chanApply, kSandwich, msuml, mcomp, dagger, prepOp,
      List.finRange, sumL_cons, sumL_nil, C.conj_one, C.conj_zero, C.mul_one,
      C.mul_zero, C.one_mul, C.zero_mul, C.add_zero, C.zero_add]
    exact fun h => one_ne_zero_C h

  /-- A constant point determines its value — so distinct values give distinct
  solutions (the rigidity of `constPoint`, `DenoteLamFix.lean:312`). -/
  theorem constPoint_injective {d : ℕ} {c c' : (⟨1⟩ : CPM) ⟶ ⟨d⟩}
      (h : constPoint c = constPoint c') : c = c' :=
    congrArg (fun f => f.app (Opposite.op 0)) h

  /-- **S4's FALSIFIER (a), AS A THEOREM**: the canonical tick algebra has two
  distinct delay solutions at `constFun 2`. -/
  theorem delay_not_unique :
      ∃ (A : TickAlgebra) (x y : unitFun ⟶ A.X),
        x ≠ y ∧ IsDelaySolution A x ∧ IsDelaySolution A y := by
    refine ⟨canonicalTick (constFun 2), constPoint (prepPoint 0), constPoint (prepPoint 1),
      ?_, delaySolution_of_point _ _, delaySolution_of_point _ _⟩
    intro h
    exact prepPoint_ne (constPoint_injective h)

  /-- **`fix` DOES NOT EXIST AT A CONSTANT CARRIER**: the plan's
  `fix : (▷X ⟶ X) → (1 ⟶ X)` cannot be a function of the tick with a unique
  value at `constFun 2`. This is the honest S4 verdict at the table's grain. -/
  theorem no_fix_of_constTwo : ¬ IsDelayFix (canonicalTick (constFun 2)) := by
    rintro ⟨x, _, huniq⟩
    have h0 : constPoint (prepPoint 0) = x := huniq _ (delaySolution_of_point _ _)
    have h1 : constPoint (prepPoint 1) = x := huniq _ (delaySolution_of_point _ _)
    exact prepPoint_ne (constPoint_injective (h0.trans h1.symm))

  /-! ## 4. THE RECOVERY: S2d's `FixRow` and S3's law ARE this cone

  A constant carrier's tick algebra is a single channel at every level
  (`constTick`), and the cone's equation then IS the row's law. So the landed
  rows are not a separate construction: they are the cone at the constant grain,
  and the hypothesis they carried (`FixRow.law`) is exactly the cone's equation —
  which is the point, because §3 shows the cone cannot supply it. -/

  /-- **A tick on a constant carrier**: the same component at every level. Its
  naturality is the identity on either side (`constFun`'s action). -/
  def constTick (d : ℕ) (s : (⟨d⟩ : CPM) ⟶ ⟨d⟩) :
      shiftAsFunctor (constFun d) ⟶ constFun d where
    app _ := s
    naturality {_ _} _ := Subtype.ext (funext fun _ => rfl)

  /-- **A `FixRow` IS a constant tick algebra** — S2d's model data read as the
  cone's data. -/
  def fixRowAlgebra {d : ℕ} (F : FixRow d) : TickAlgebra :=
    ⟨constFun d, constTick d F.step⟩

  /-- **THE IDENTIFICATION**: at a constant carrier the cone's equation on a
  point is the `FixRow`'s law. (Both sides say `value ≫ step = value`; this is
  the theorem that says so about the two structures.) -/
  theorem fixRow_iff_delaySolution {d : ℕ} (F : FixRow d) (c : (⟨1⟩ : CPM) ⟶ ⟨d⟩) :
      IsDelaySolution (fixRowAlgebra F) (constPoint c) ↔ c ≫ F.step = c := by
    constructor
    · intro h
      have h1 := congrArg (fun f => f.app (Opposite.op 0)) h
      rw [NatTrans.comp_app] at h1
      have h2 : c = c ≫ F.step := h1
      exact h2.symm
    · intro h
      refine NatTrans.ext ?_
      funext n
      have h1 : (shiftNat (constPoint c) ≫ constTick d F.step).app n = c ≫ F.step := by
        rw [NatTrans.comp_app]
        rfl
      show c = (shiftNat (constPoint c) ≫ constTick d F.step).app n
      rw [h1]
      exact h.symm

  /-- **S3'S GUARDED LAW IS THE CONE'S LAW AT THE CONSTANT GRAIN** — the recovery
  the brief asks for, as an `Iff` between the cone's equation on `denote_fix F`
  and `denote_fix_guarded_law` at every level. -/
  theorem cone_recovers_guarded_law {d : ℕ} (F : FixRow d) :
      IsDelaySolution (fixRowAlgebra F) (denote_fix F)
        ↔ (∀ n : ℕᵒᵖ, (shiftNat (denote_fix F)).app n ≫ F.step
            = (denote_fix F).app n) := by
    constructor
    · intro h n
      have hc : F.value ≫ F.step = F.value :=
        (fixRow_iff_delaySolution F F.value).mp h
      exact hc
    · intro h
      refine (fixRow_iff_delaySolution F F.value).mpr ?_
      exact h (Opposite.op 0)

end Companion
