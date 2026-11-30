/-
  Companion/DenoteLamFix.lean — S2d of the QGDT denotation campaign: WALL B, the
  last two rows of the term table. `Companion/Denote.lean` names the wall
  (§3 there: `lam`, `fix`, and the point forms of `obj`/`terminate` need a map
  from a channel to a POINT of the Choi carrier, and the two-way statement that
  makes such a point a state is the companion's, over ℂ). This file carries the
  two rows at the grain that wall actually allows, and states the grain exactly.

  §0 WHICH `▷` THE FIX ROW USES, AND WHY (plan risk R6). The public lane carries
  two different `▷`'s and they are NOT interchangeable:

  * `Cpm.shiftP` / this companion's `shiftAsFunctor` (= `laterFun`, S0) is
    precomposition with the successor: `(▷F).obj n = F.obj (n+1)`
    (`laterFun_obj`). Under it the guarded equation `X = g ∘ ▷X` reads
    `X(n) = g(X(n+1))` — the value at a level DETERMINED BY THE FUTURE one.
    That is the anti-guarded reading `Cpm/Fixpoint.lean:31-37` excludes and the
    lane's falsifier refutes (`notes/probes/falsify-fixpoint.py`: the streak
    never stabilizes a prefix).
  * the DELAY of `Cpm/Fixpoint.lean:284` (`guardStep`/`stream`): the value one
    tick later is the step applied to the value one tick back,
    `stream (t+1) = step (stream t)`. That is the reading under which the
    guarded equation is PRODUCTIVE, and it is the one
    `guard_fixpoint_unique` (Fixpoint.lean:332) is a theorem about.

  This file states `fix` under the DELAY: the orbit (§3) is COMPOSITION in CPM
  (`value at n+1 = value at n ≫ step`), its uniqueness is
  `Cpm.guard_fixpoint_unique`'s induction at that grain, and the lane's own
  concrete theorems are cited at their own index (§5). The ROW itself cannot be
  the orbit, and the reason is measured, not chosen: `constFun_component_rigid`
  (§3) proves that a natural transformation between two CONSTANT presheaves has
  ALL its components equal, so between CONSTANT presheaves a level-varying
  state family is no arrow at all — the delay's ticks are not the presheaf's
  indexes. (The universal reading is FALSE: into a non-constant target, e.g.
  `streamFun`'s non-identity tick, varying components are possible — the tick
  kills off-diagonals without forcing equality. This file's uses are constant
  carriers, where the statement is exact.) The
  row is therefore MODEL DATA with the fixed-point law as a field (§4), which is
  the brief's authorized route for a guarded fixpoint whose closed form resists;
  the law is inhabited by the orbit whenever the step is idempotent (the lane's
  own tick), and `fixPoint_isFixed_of_idem` proves that.

  §1-§2+§6 THE LAM ROW'S TWO-WAY ROUTE. `lam`'s body is a channel in `(γ, x)`
  jointly, and `lam` denotes as the Choi POINT of that body — a state on
  `arrowFun`'s carrier. The public lane's `kraus_choi_form` (`Cpm/Choi.lean:35`)
  is ONE-WAY over ℚ(i) and would be a one-way theorem wearing a two-way name if
  it were cited for this. The two-way statement is the companion's
  `choi_psd_iff_kraus_ℂ` (`ChoiComplex.lean:223`) over ℂ through `toComplex`
  (`Complex.lean:39`), and §1 routes through it: the channel's chosen
  presentation exhibits the `∃` side, PSD + `ptrace1Mat = 1` are that theorem's
  `mp`, and `matToC_chanChoi` records that the lane's own `choi` is the
  ENTRYWISE CONJUGATE of the ℂ-native matrix — a grain the row must not gloss.
  §2 is the other half CPM can state: the point DETERMINES the arrow.

  §6 IS THE ROW ITSELF, and it does not need the two-way theorem's `mpr`: a point
  of `arrowFun`'s carrier is an arrow of CPM, i.e. a channel `⟨1⟩ ⟶ ⟨dB*dA⟩`
  with a ℚ(i)-valued Kraus list, and `choi_psd_iff_kraus_ℂ`'s `mpr` produces a
  Kraus list over ℂ (ℂ ⊋ ℚ(i); the lane's witness that the inclusion is strict is
  `J3_psd_ℂ` against the public probe). So the row's normalization by `dim A` is
  built in ℚ(i), by spreading the body's Kraus list `dim A` times at scale
  `1/dim A` — `dim A · (1/dim A)² = 1/dim A` — and §6 proves the point's entry
  formula (`lamSpread_state`) and its trace preservation (`lamOps_tp`) rather
  than assuming either.
-/
import Companion.Denote
import Companion.ChoiComplex

open CategoryTheory
open scoped MatrixOrder ComplexOrder

namespace Companion

  /-! ## 0. The bridge at a `Fin` grain

  `IsChannel`'s presentation is an existential over a bare `Type` carrying only
  a `List`; every ℂ statement of `Companion/ChoiComplex.lean` sums over a
  `Fintype`. The lemmas below are the one place the two grains meet: the chosen
  list read back as a `Fin`-indexed family over ITSELF. Nothing is added to the
  presentation — the family and the list are the same data — which is why the
  bridge needs no new hypothesis on the channel. -/

  /-- The chosen Kraus list, reindexed by its own length. -/
  theorem map_get_finRange {κ : Type} (κs : List κ) (f : κ → C) :
      (List.finRange κs.length).map (fun j => f (κs.get j)) = κs.map f := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_map, List.length_finRange, List.length_map]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.get_eq_getElem, List.getElem_map]
      congr 1

  /-- The PUBLIC lane's Choi matrix is unchanged by the reindexing. (In this
  namespace `choi` is `Companion`'s four-index form, DenoteObj §9; the lane's —
  and `matToC_choi`'s — is the root `choi` on the product index, so it is named
  `_root_.choi` below.) -/
  theorem root_choi_fin_index {κ α β : Type} (κs : List κ) (K : κ → Mat β α) :
      _root_.choi κs K
        = _root_.choi (List.finRange κs.length) (fun j => K (κs.get j)) := by
    funext p q
    exact congrArg sumL (map_get_finRange κs
      (fun i => C.mul (K i p.1 p.2) (C.conj (K i q.1 q.2)))).symm

  /-- The TP matrix is unchanged by the reindexing. -/
  theorem tpSum_fin_index {κ α β : Type} (βs : List β) (κs : List κ)
      (K : κ → Mat β α) (a a' : α) :
      tpSum βs κs K a a' = tpSum βs (List.finRange κs.length) (fun j => K (κs.get j)) a a' := by
    exact congrArg sumL (map_get_finRange κs
      (fun i => sumL (βs.map (fun b => C.mul (C.conj (K i b a)) (K i b a'))))).symm

  /-- Trace preservation survives the reindexing — so the channel's TP witness is
  exactly the hypothesis `isTP_iff_mat` needs. -/
  theorem isTP_fin_index {κ α β : Type} [DecidableEq α] (βs : List β)
      (κs : List κ) (K : κ → Mat β α) (h : IsTP βs κs K) :
      IsTP βs (List.finRange κs.length) (fun j => K (κs.get j)) := by
    unfold IsTP at h ⊢
    funext a a'
    rw [← tpSum_fin_index βs κs K a a']
    exact congrFun (congrFun h a) a'

  /-! ## 1. `lam`'s two-way route: the Choi point of a channel, over ℂ

  The statement the campaign's correctness surface demands is that a channel
  `A ⟶ B` and a STATE on the Choi carrier `β × α` are the same information. Over
  ℂ that is `choi_psd_iff_kraus_ℂ`; the two lemmas below are its two halves read
  at CPM's grain. -/

  /-- The ℂ-native Choi matrix of an arrow's chosen presentation, at the `Fin`
  grain: `matrix`'s index is `β × α`, `β` = the target cell, `α` = the source
  cell. -/
  noncomputable def chanChoiMat {m n : CPM} (f : m ⟶ n) :
      Matrix (Fin n.dim × Fin m.dim) (Fin n.dim × Fin m.dim) ℂ :=
    choiMatrix (fun j : Fin (chanList f).length => matToC (chanOps f ((chanList f).get j)))

  /-- **The channel's point is a STATE — proved BY the two-way theorem.** The
  chosen presentation exhibits the `∃` side of `choi_psd_iff_kraus_ℂ` (its
  `IsTPMat` clause is the arrow's own TP witness through `isTP_iff_mat`), so PSD
  and `ptrace1Mat = 1` are that theorem's `mp`, over ℂ, through `toComplex`.

  This is the direction the public lane's one-way `kraus_choi_form` would also
  give (`Kraus → sum of Hermitian squares`); it is stated through the two-way
  theorem on purpose, because it is the half the LAM ROW has to consume and the
  file's header records what the other half costs. -/
  theorem chanChoiMat_psd {m n : CPM} (f : m ⟶ n) : (chanChoiMat f).PosSemidef :=
    ((choi_psd_iff_kraus_ℂ (chanChoiMat f)).mp
      ⟨Fin (chanList f).length, inferInstance,
        (fun j => matToC (chanOps f ((chanList f).get j))), rfl,
        (isTP_iff_mat (List.finRange n.dim) (List.nodup_finRange n.dim)
          (fun b => List.mem_finRange b) (List.finRange (chanList f).length)
          (List.nodup_finRange _) (fun i => List.mem_finRange i)
          (fun j => chanOps f ((chanList f).get j))).mp
          (isTP_fin_index (List.finRange n.dim) (chanList f) (chanOps f) (chanTP f))⟩).1

  /-- **The channel's point is TP-NORMALIZED**: `ptrace1` of the Choi matrix is
  the identity on the source — the same two-way theorem, its second component. -/
  theorem chanChoiMat_ptrace {m n : CPM} (f : m ⟶ n) : ptrace1Mat (chanChoiMat f) = 1 :=
    ((choi_psd_iff_kraus_ℂ (chanChoiMat f)).mp
      ⟨Fin (chanList f).length, inferInstance,
        (fun j => matToC (chanOps f ((chanList f).get j))), rfl,
        (isTP_iff_mat (List.finRange n.dim) (List.nodup_finRange n.dim)
          (fun b => List.mem_finRange b) (List.finRange (chanList f).length)
          (List.nodup_finRange _) (fun i => List.mem_finRange i)
          (fun j => chanOps f ((chanList f).get j))).mp
          (isTP_fin_index (List.finRange n.dim) (chanList f) (chanOps f) (chanTP f))⟩).2

  /-- **The lane's own Choi form, read through the bridge.** The public lane
  conjugates the SECOND factor (`choi`) and this file's ℂ spelling the first
  (`choiMatrix`), which is the convention difference `matToC_choi` records: the
  two matrices are entrywise conjugate, not equal. Stated so that no later row
  can cite §1's ℂ statement as if it were a statement about the lane's own
  `choi` — that identification is the one an implementer would make by mistake. -/
  theorem matToC_chanChoi {m n : CPM} (f : m ⟶ n) :
      matToC (_root_.choi (chanList f) (chanOps f)) = (chanChoiMat f).map star := by
    rw [root_choi_fin_index (chanList f) (chanOps f)]
    exact matToC_choi (List.finRange (chanList f).length) (List.nodup_finRange _)
      (fun i => List.mem_finRange i) (fun j => chanOps f ((chanList f).get j))

  /-- **The carrier's STATES are the channels — over ℂ, which is where the
  `mpr` lives.** `choi_psd_iff_kraus_ℂ`'s other direction, named here because it
  is the half the rows that CONSUME an arrow need (`fix`, and the `value`
  point): a PSD matrix whose `ptrace1` is the identity has a TP Kraus family.

  THE GRAIN, stated plainly: this `∃` is over ℂ-valued Kraus operators
  (`Matrix β α ℂ`). CPM's arrows carry `C = ℚ(i)` entries, and `toComplex` is
  injective and not surjective (`Complex.lean`'s own header), so this theorem
  does NOT hand back an arrow of CPM: a ℂ-PSD state with ℚ(i) entries need not
  be a ℚ(i) sum of Hermitian squares — the lane's witness for the inclusion
  being strict is `J3_psd_ℂ` (ChoiComplex §witness pair) against the public
  probe. Reading an arrow's point as an arrow is therefore NOT free at CPM's
  grain, and §3-§4's fix row says so instead of assuming it. -/
  theorem carrier_state_has_kraus_ℂ {α β : Type} [Fintype α] [Fintype β]
      [DecidableEq α] (J : Matrix (β × α) (β × α) ℂ) (hpsd : J.PosSemidef)
      (htp : ptrace1Mat J = 1) :
      ∃ (κ : Type) (_ : Fintype κ) (K : κ → Matrix β α ℂ),
        choiMatrix K = J ∧ IsTPMat K :=
    (choi_psd_iff_kraus_ℂ J).mpr ⟨hpsd, htp⟩

  /-! ## 2. The point DETERMINES the channel

  The other half of "the carrier's points ARE the channels", and the half CPM can
  state without leaving ℚ(i): an arrow's action is its Choi form at matrix units
  (`action_apply`), so two arrows with the same point have the same action. No
  presentation-independence is needed — both sides read their OWN chosen
  presentation. -/

  /-- **Two arrows with the same Choi point are the same arrow.** -/
  theorem choi_determines {m n : CPM} (f g : m ⟶ n)
      (h : ∀ (b b' : Fin n.dim) (a a' : Fin m.dim),
        choi (chanList f) (chanOps f) b b' a a' = choi (chanList g) (chanOps g) b b' a a') :
      f = g := by
    refine Subtype.ext (funext fun ρ => ?_)
    funext c c'
    rw [action_apply f ρ c c', action_apply g ρ c c']
    refine sumL_map_congr (fun a _ => ?_)
    refine sumL_map_congr (fun a' _ => ?_)
    rw [h c c' a a']

  /-! ## 3. `fix`: the delay's orbit — and the reason the table cannot hold it as a family

  `Cpm/Fixpoint.lean`'s guarded functional reads the value ONE TICK BACK
  (`guardStep σ X (t+1) = step (X t)`), and its solution `stream` is unique.
  The orbit below is that recursion at the categorical grain, where every value
  is an arrow and trace preservation is therefore never in question. §4 then
  records the measurement that decides how the ROW may be stated: a natural
  transformation between two CONSTANT presheaves has all its components equal,
  so a level-varying state family is not an arrow of `[ωᵒᵖ, CPM]` at all — the
  delay's time is the chain's, not the level index's. -/

  /-- The guarded step's data: a channel `d ⟶ d` and a seed POINT `1 ⟶ d`. -/
  structure Guarded (d : ℕ) where
    /-- The step, consumed at the value one tick back. -/
    step : (⟨d⟩ : CPM) ⟶ ⟨d⟩
    /-- The seed: the value at the first tick. -/
    seed : (⟨1⟩ : CPM) ⟶ ⟨d⟩

  /-- **The productive solution, at the point grain**: the seed, then the step
  applied to the value one tick back — the DELAY of `Cpm/Fixpoint.lean:284`,
  read in the category. -/
  noncomputable def fixPoint {d : ℕ} (G : Guarded d) : ℕ → ((⟨1⟩ : CPM) ⟶ ⟨d⟩)
    | 0 => G.seed
    | n + 1 => fixPoint G n ≫ G.step

  /-- The seed is the value at tick zero. -/
  theorem fixPoint_zero {d : ℕ} (G : Guarded d) : fixPoint G 0 = G.seed := rfl

  /-- **THE GUARDED EQUATION, DELAY READING**: the value at `n+1` is the value at
  `n` composed with the step — one tick later, one tick back. -/
  theorem fixPoint_succ {d : ℕ} (G : Guarded d) (n : ℕ) :
      fixPoint G (n + 1) = fixPoint G n ≫ G.step := rfl

  /-- The action recursion, in the lane's spelling: the value one tick later is
  the step's ACTION applied to the value one tick back. -/
  theorem fixPoint_val {d : ℕ} (G : Guarded d) (n : ℕ) (ρ : Mat (Fin 1) (Fin 1)) :
      (fixPoint G (n + 1)).val ρ = G.step.val ((fixPoint G n).val ρ) :=
    channel_comp_apply (fixPoint G n) G.step ρ

  /-- **UNIQUENESS**: a point family with the same seed and the same (delay)
  recursion IS the orbit — `Cpm.guard_fixpoint_unique`'s induction, at the
  categorical grain. -/
  theorem fixPoint_unique {d : ℕ} (G : Guarded d)
      (Y : ℕ → ((⟨1⟩ : CPM) ⟶ ⟨d⟩)) (h0 : Y 0 = G.seed)
      (h : ∀ n, Y (n + 1) = Y n ≫ G.step) : Y = fixPoint G := by
    funext n
    induction n with
    | zero => exact h0
    | succ k ih => rw [h k, ih, fixPoint_succ]

  /-- **THE RIGIDITY OF CONSTANT PRESHEAVES.** A natural transformation between
  two constant presheaves has ONE component: its naturality square is the
  identity composed on either side, so it forces `φ.app X = φ.app Y` for every
  pair joined by an arrow. Consequence for this table (and the reason §5's row
  is model data): a state family that VARIES with the level is not an arrow
  `unitFun ⟶ objOf a` — the delay's ticks cannot be the indexes. -/
  theorem constFun_component_rigid {d e : ℕ} (φ : constFun d ⟶ constFun e)
      {X Y : ℕᵒᵖ} (f : X ⟶ Y) : φ.app X = φ.app Y := by
    have h := φ.naturality f
    simp only [constFun, Category.id_comp, Category.comp_id] at h
    exact h.symm

  /-! ## 4. The fix row as model data, with its law

  §3's rigidity says the row cannot be the orbit; `Denote.lean`'s §3 said the
  same from the other end (the fix row needs the carrier's point read back as a
  channel). So the row is stated the way the brief authorizes for a guarded
  fixpoint whose closed form resists: MODEL DATA with a STATED LAW, and the
  law is not vacuous — the two theorems below show it is inhabited by the
  orbit whenever the step is idempotent (which is the lane's own tick) and that
  the lane's uniqueness forces the value wherever the chain is the lane's. -/

  /-- **THE FIX ROW**: the step, the seed, and the value the row denotes, with
  the guarded equation's fixed-point law as a FIELD — the parameter and its law
  in one place, so no reader has to guess which of the two was assumed. -/
  structure FixRow (d : ℕ) where
    /-- The body's point read back as a channel — the model's choice (§5). -/
    step : (⟨d⟩ : CPM) ⟶ ⟨d⟩
    /-- The seed of the guarded iteration. -/
    seed : (⟨1⟩ : CPM) ⟶ ⟨d⟩
    /-- The row's denotation: `fix body`'s value as a point of `objOf a`. -/
    value : (⟨1⟩ : CPM) ⟶ ⟨d⟩
    /-- **THE LAW**: the row's value is a fixed point of the guarded step. -/
    law : value ≫ step = value

  /-- **The law is inhabited**: for an idempotent step, the orbit's value after
  the first tick satisfies it. (The lane's tick is idempotent —
  `Cpm.dephase_idem` — so this is the case its own tower is in.) -/
  theorem fixPoint_isFixed_of_idem {d : ℕ} (G : Guarded d)
      (hidem : G.step ≫ G.step = G.step) (n : ℕ) (hn : 0 < n) :
      fixPoint G n ≫ G.step = fixPoint G n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [fixPoint_succ, Category.assoc, hidem]

  /-- **The row as an arrow of the table**: a POINT of a constant presheaf is a
  single state repeated at every level — the only shape §3's rigidity leaves —
  so the row is `constPoint` applied to the model's value. -/
  noncomputable def constPoint {d : ℕ} (c : (⟨1⟩ : CPM) ⟶ ⟨d⟩) :
      unitFun ⟶ constFun d where
    app _ := c
    naturality {_X _Y} _f := by
      simp only [unitFun, constFun, Category.id_comp, Category.comp_id]

  /-- **`fix`'s TABLE ROW**: the model's value, as a point of `objOf a`
  (`a`'s cell is `d`). -/
  noncomputable def denote_fix {d : ℕ} (F : FixRow d) : unitFun ⟶ constFun d :=
    constPoint F.value

  /-- **THE ROW'S LAW, at the table's grain**: the row's point is a fixed point
  of the guarded step — the `FixRow.law` field, carried to the arrow. -/
  theorem denote_fix_law {d : ℕ} (F : FixRow d) (n : ℕᵒᵖ) :
      (denote_fix F).app n ≫ F.step = (denote_fix F).app n := F.law

  /-! ## 5. The lane's own guard law, cited at its own index

  `Cpm/Fixpoint.lean` states the delay on the lane's concrete tower: the stream
  is a fixed point of `guardStep` and the UNIQUE one. Those are the theorems the
  plan's fix clause names, and the row above must agree with them wherever the
  chain is the lane's — so they are cited here rather than re-proved, and §3's
  orbit is the same recursion transported to the categorical grain (where the
  only difference is that the step is an arrow rather than a `Chain`'s
  `κ`-presentation; a `Chain` needs an `idStep` at the SAME Kraus index, which an
  arbitrary arrow does not carry, so the orbit cannot be built by `Chain` in
  general — `dephaseChain` is the lane's instance that can). -/

  /-- The tower's stream is a fixed point of the concrete guarded functional. -/
  theorem tower_stream_isFixed :
      guardStep dephaseChain seedBits (stream dephaseChain seedBits)
        = stream dephaseChain seedBits :=
    dephase_fixpoint_is_fixpoint

  /-- ... and it is the UNIQUE one: every fixed point of the concrete guarded
  functional is that stream. -/
  theorem tower_stream_unique (X : Nat → Mat Bool Bool)
      (hX : guardStep dephaseChain seedBits X = X) :
      X = stream dephaseChain seedBits :=
    dephase_fixpoint_unique X hX

  /-- The tower's stream stabilizes after ONE tick — the lane's own measurement
  that the delay is productive at the tower (the tick is idempotent). -/
  theorem tower_stream_stabilizes (t : Nat) :
      stream dephaseChain seedBits (t + 1)
        = chanApply bitAs bitAs dephaseOps seedBits :=
    dephase_stream_stabilizes t


  /-! ## 6. THE LAM ROW: the normalized Choi point as an arrow of CPM

  §1 proved the two-way content over ℂ; the ROW needs a ℚ(i)-valued channel, and
  the only thing missing is the NORMALIZATION `1/dim A` on a rational field. The
  observation that makes it rational is cheap and exact: the spread presentation
  takes `dim A` copies of the body's Kraus list, scaled by `1/dim A`, so that
  `dim A · (1/dim A)² = 1/dim A` — the state's trace comes out to 1 without ever
  leaving ℚ(i), and `1/dim A` is a rational number, not a square root. (§1's ℂ
  route is not what builds the arrow: `choi_psd_iff_kraus_ℂ`'s `mpr` would give a
  ℂ-valued Kraus list, and CPM's arrows carry ℚ(i) entries.)

  The scalar arithmetic below is the whole cost of the normalization, and it is
  stated once: `lamSpread_state` is the state's entry formula, `lamOps_tp` is
  trace preservation (the same bookkeeping at the diagonal), and
  `lamPoint_isChannel` is the row's type. -/

  /-- `ofRat` is additive. -/
  theorem ofRat_add (a b : Rat) : C.ofRat (a + b) = C.add (C.ofRat a) (C.ofRat b) := by
    refine C.ext ?_ ?_ <;> simp [C.ofRat, C.add]

  /-- `ofRat` is multiplicative. -/
  theorem ofRat_mul (a b : Rat) : C.ofRat (a * b) = C.mul (C.ofRat a) (C.ofRat b) := by
    refine C.ext ?_ ?_ <;> simp [C.ofRat, C.mul]

  /-- `ofRat` is fixed by the lane's conjugation — a real scalar. -/
  theorem conj_ofRat (a : Rat) : C.conj (C.ofRat a) = C.ofRat a := by
    refine C.ext ?_ ?_ <;> simp [C.ofRat, C.conj]

  /-- The normalizing scalar `1/dim A`. -/
  noncomputable def invDim (m : ℕ) : C := C.ofRat (1 / (m : Rat))

  /-- The normalizer is real. -/
  theorem conj_invDim (m : ℕ) : C.conj (invDim m) = invDim m := conj_ofRat _

  /-- A constant sum: `m` copies of `z` is `m · z`. -/
  theorem sumL_map_const (m : ℕ) (z : C) :
      sumL ((List.finRange m).map (fun _ => z)) = C.mul (C.ofRat (m : Rat)) z := by
    induction m with
    | zero => exact (C.zero_mul z).symm
    | succ k ih =>
      rw [List.finRange_succ, List.map_cons, sumL_cons, List.map_map]
      have hc : List.map ((fun _ => z) ∘ Fin.succ) (List.finRange k)
          = List.map (fun _ => z) (List.finRange k) := by
        apply List.map_congr_left
        intro a _
        rfl
      rw [hc, ih]
      rw [Nat.cast_succ, ofRat_add, C.add_mul]
      have h1 : C.ofRat 1 = C.one := rfl
      rw [h1, C.one_mul]
      exact C.add_comm z (C.mul (C.ofRat (k : Rat)) z)

  /-- The same, for a summand that is only PROPOSITIONALLY constant in the index
  (the spread's copies are equal by `rfl` but not syntactically). -/
  theorem sumL_map_const_of (m : ℕ) (F : Fin m → C) (z : C) (h : ∀ j, F j = z) :
      sumL ((List.finRange m).map F) = C.mul (C.ofRat (m : Rat)) z := by
    rw [show (List.finRange m).map F = (List.finRange m).map (fun _ => z) from
      List.map_congr_left (fun j _ => h j), sumL_map_const]

  /-- The middle-two swap: `(a·b)·(c·d) = (a·c)·(b·d)`. -/
  theorem mul4_swap (a b c d : C) :
      C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
    rw [C.mul_assoc a b (C.mul c d), ← C.mul_assoc b c d, C.mul_comm b c,
      C.mul_assoc c b d, ← C.mul_assoc a c (C.mul b d)]

  /-- A scalar times two vectors' product: `(c·u)·(c·v) = (c·c)·(u·v)`. -/
  theorem scale_scale (c u v : C) :
      C.mul (C.mul c u) (C.mul c v) = C.mul (C.mul c c) (C.mul u v) := by
    rw [C.mul_assoc, C.mul_assoc, ← C.mul_assoc u c v, C.mul_comm u c, C.mul_assoc c u v,
      ← C.mul_assoc c c (C.mul u v)]

  /-- `(1/d)·d = 1` — the reason the normalization is rational. -/
  theorem dim_cancel (m : ℕ) (hm : 0 < m) :
      C.mul (invDim m) (C.ofRat (m : Rat)) = C.one := by
    rw [invDim, ← ofRat_mul]
    have hm' : (m : Rat) ≠ 0 := by
      have h : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      exact ne_of_gt h
    have h1 : (1 / (m : Rat)) * (m : Rat) = 1 := by field_simp
    rw [h1]
    rfl

  /-- `(1/d)²·d = 1/d` — the copies' scale. -/
  theorem scale_dim (m : ℕ) (hm : 0 < m) :
      C.mul (C.mul (invDim m) (invDim m)) (C.ofRat (m : Rat)) = invDim m := by
    rw [C.mul_assoc, C.mul_comm (invDim m) (C.ofRat (m : Rat)), ← C.mul_assoc,
      dim_cancel m hm, C.one_mul]

  /-- The same with a vector on the right — the form the state's formula has. -/
  theorem scale_dim_mul (m : ℕ) (hm : 0 < m) (u : C) :
      C.mul (C.ofRat (m : Rat)) (C.mul (C.mul (invDim m) (invDim m)) u)
        = C.mul (invDim m) u := by
    rw [← C.mul_assoc, C.mul_comm (C.ofRat (m : Rat)) (C.mul (invDim m) (invDim m)),
      scale_dim m hm]

  /-- The diagonal of the identity sums to the dimension. -/
  theorem sumL_matId_diag (m : ℕ) :
      sumL ((List.finRange m).map (fun b => matId (Fin m) b b)) = C.ofRat (m : Rat) := by
    have h : (List.finRange m).map (fun b => matId (Fin m) b b)
        = (List.finRange m).map (fun _ => C.one) := by
      refine List.map_congr_left (fun b _ => ?_)
      simp [matId]
    rw [h, sumL_map_const, C.mul_one]

  /-- **THE SPREAD PRESENTATION**: the body's chosen Kraus list, `dim A` times
  over, each op flattened to a column of the carrier's cell and scaled by
  `1/dim A`. Its Kraus index is `chanKappa f × Fin dim A`. -/
  noncomputable def lamOps {m n : CPM} (f : m ⟶ n) :
      (chanKappa f × Fin m.dim) → Mat (Fin n.dim × Fin m.dim) (Fin 1) :=
    fun r b _ => C.mul (invDim m.dim) (chanOps f r.1 b.1 b.2)

  /-- A spread op's squared module: the scalar's square times the body's. -/
  theorem lamOps_conj_mul {m n : CPM} (f : m ⟶ n) (r : chanKappa f × Fin m.dim)
      (b : Fin n.dim × Fin m.dim) :
      C.mul (C.conj (lamOps f r b (0 : Fin 1))) (lamOps f r b (0 : Fin 1))
        = C.mul (C.mul (invDim m.dim) (invDim m.dim))
            (C.mul (C.conj (chanOps f r.1 b.1 b.2)) (chanOps f r.1 b.1 b.2)) := by
    show C.mul (C.conj (C.mul (invDim m.dim) (chanOps f r.1 b.1 b.2)))
        (C.mul (invDim m.dim) (chanOps f r.1 b.1 b.2)) = _
    rw [C.conj_mul, conj_invDim, scale_scale]

  /-- The same at two different carrier entries — the state's off-diagonal. -/
  theorem lamOps_conj_mul' {m n : CPM} (f : m ⟶ n) (r : chanKappa f × Fin m.dim)
      (p q : Fin n.dim × Fin m.dim) :
      C.mul (C.conj (lamOps f r p (0 : Fin 1))) (lamOps f r q (0 : Fin 1))
        = C.mul (C.mul (invDim m.dim) (invDim m.dim))
            (C.mul (C.conj (chanOps f r.1 p.1 p.2)) (chanOps f r.1 q.1 q.2)) := by
    show C.mul (C.conj (C.mul (invDim m.dim) (chanOps f r.1 p.1 p.2)))
        (C.mul (invDim m.dim) (chanOps f r.1 q.1 q.2)) = _
    rw [C.conj_mul, conj_invDim, scale_scale]

  /-- **THE STATE'S ENTRY FORMULA**: the spread presentation's action sums to
  `(1/dim A)` times the body's Choi form (in the first-conjugated convention of
  `tpSum`/`choiMatrix`). This IS "lam denotes as the Choi point of its body", at
  the grain the point lives on: the product index `Fin n.dim × Fin m.dim`. -/
  theorem lamSpread_state {m n : CPM} (f : m ⟶ n) (hm : 0 < m.dim)
      (p q : Fin n.dim × Fin m.dim) :
      sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          C.mul (C.conj (lamOps f r p (0 : Fin 1))) (lamOps f r q (0 : Fin 1))))
        = C.mul (invDim m.dim)
            (sumL ((chanList f).map (fun i =>
              C.mul (C.conj (chanOps f i p.1 p.2)) (chanOps f i q.1 q.2)))) := by
    rw [show sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          C.mul (C.conj (lamOps f r p (0 : Fin 1))) (lamOps f r q (0 : Fin 1))))
        = sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          C.mul (C.mul (invDim m.dim) (invDim m.dim))
            (C.mul (C.conj (chanOps f r.1 p.1 p.2)) (chanOps f r.1 q.1 q.2)))) from
      sumL_map_congr (fun r _ => lamOps_conj_mul' f r p q)]
    rw [sumL_pair_map (chanList f) (List.finRange m.dim) (fun r =>
      C.mul (C.mul (invDim m.dim) (invDim m.dim))
        (C.mul (C.conj (chanOps f r.1 p.1 p.2)) (chanOps f r.1 q.1 q.2)))]
    rw [show sumL ((chanList f).map (fun i => sumL ((List.finRange m.dim).map (fun j =>
          C.mul (C.mul (invDim m.dim) (invDim m.dim))
            (C.mul (C.conj (chanOps f (i, j).1 p.1 p.2)) (chanOps f (i, j).1 q.1 q.2))))))
        = sumL ((chanList f).map (fun i =>
            C.mul (C.ofRat (m.dim : Rat))
              (C.mul (C.mul (invDim m.dim) (invDim m.dim))
                (C.mul (C.conj (chanOps f i p.1 p.2)) (chanOps f i q.1 q.2))))) from by
      refine sumL_map_congr (fun i _ => ?_)
      exact sumL_map_const_of m.dim _ _ (fun j => rfl)]
    rw [← sumL_map_mul_left, ← sumL_map_mul_left, scale_dim_mul m.dim hm]

  /-- **TRACE PRESERVATION OF THE POINT** — the spread presentation is a channel
  on the carrier's cell (the diagonal of `lamSpread_state`, summed). -/
  theorem lamOps_tp {m n : CPM} (f : m ⟶ n) (hm : 0 < m.dim) :
      IsTP (kronElems (List.finRange n.dim) (List.finRange m.dim))
        (kronElems (chanList f) (List.finRange m.dim)) (lamOps f) := by
    unfold IsTP
    funext a a'
    obtain rfl : a = a' := Subsingleton.elim a a'
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim a 0
    have hm1 : matId (Fin 1) (0 : Fin 1) (0 : Fin 1) = C.one := by simp [matId]
    rw [hm1]
    show sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
            C.mul (C.conj (lamOps f r b (0 : Fin 1))) (lamOps f r b (0 : Fin 1))))))
        = C.one
    rw [show sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
            C.mul (C.conj (lamOps f r b (0 : Fin 1))) (lamOps f r b (0 : Fin 1))))))
        = sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
            C.mul (C.mul (invDim m.dim) (invDim m.dim))
              (C.mul (C.conj (chanOps f r.1 b.1 b.2)) (chanOps f r.1 b.1 b.2)))))) from
      sumL_map_congr (fun r _ => sumL_map_congr (fun b _ => lamOps_conj_mul f r b))]
    rw [show sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
          sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
            C.mul (C.mul (invDim m.dim) (invDim m.dim))
              (C.mul (C.conj (chanOps f r.1 b.1 b.2)) (chanOps f r.1 b.1 b.2))))))
        = C.mul (C.mul (invDim m.dim) (invDim m.dim))
            (sumL ((kronElems (chanList f) (List.finRange m.dim)).map (fun r =>
              sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
                C.mul (C.conj (chanOps f r.1 b.1 b.2)) (chanOps f r.1 b.1 b.2)))))) from by
      refine Eq.trans (sumL_map_congr (fun r _ => (sumL_map_mul_left
        (C.mul (invDim m.dim) (invDim m.dim)) _ _).symm))
        (sumL_map_mul_left (C.mul (invDim m.dim) (invDim m.dim)) _ _).symm]
    rw [sumL_pair_map (chanList f) (List.finRange m.dim) (fun r =>
      sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
        C.mul (C.conj (chanOps f r.1 b.1 b.2)) (chanOps f r.1 b.1 b.2))))]
    rw [show sumL ((chanList f).map (fun i => sumL ((List.finRange m.dim).map (fun j =>
          sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
            C.mul (C.conj (chanOps f (i, j).1 b.1 b.2)) (chanOps f (i, j).1 b.1 b.2)))))))
        = sumL ((chanList f).map (fun i =>
            C.mul (C.ofRat (m.dim : Rat))
              (sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
                C.mul (C.conj (chanOps f i b.1 b.2)) (chanOps f i b.1 b.2)))))) from by
      refine sumL_map_congr (fun i _ => ?_)
      exact sumL_map_const_of m.dim _ _ (fun j => rfl)]
    rw [← sumL_map_mul_left]
    rw [show sumL ((chanList f).map (fun i =>
          sumL ((kronElems (List.finRange n.dim) (List.finRange m.dim)).map (fun b =>
            C.mul (C.conj (chanOps f i b.1 b.2)) (chanOps f i b.1 b.2)))))
        = sumL ((chanList f).map (fun i => sumL ((List.finRange n.dim).map (fun b1 =>
            sumL ((List.finRange m.dim).map (fun b2 =>
              C.mul (C.conj (chanOps f i b1 b2)) (chanOps f i b1 b2))))))) from
      sumL_map_congr (fun i _ => sumL_pair_map (List.finRange n.dim) (List.finRange m.dim)
        (fun b => C.mul (C.conj (chanOps f i b.1 b.2)) (chanOps f i b.1 b.2)))]
    rw [show sumL ((chanList f).map (fun i => sumL ((List.finRange n.dim).map (fun b1 =>
            sumL ((List.finRange m.dim).map (fun b2 =>
              C.mul (C.conj (chanOps f i b1 b2)) (chanOps f i b1 b2)))))))
        = sumL ((List.finRange m.dim).map (fun b2 => sumL ((chanList f).map (fun i =>
            sumL ((List.finRange n.dim).map (fun b1 =>
              C.mul (C.conj (chanOps f i b1 b2)) (chanOps f i b1 b2))))))) from by
      refine Eq.trans (sumL_map_congr (fun i _ => sumL_comm (List.finRange n.dim)
        (List.finRange m.dim) (fun b1 b2 =>
          C.mul (C.conj (chanOps f i b1 b2)) (chanOps f i b1 b2)))) ?_
      exact sumL_comm (chanList f) (List.finRange m.dim) (fun i b2 =>
        sumL ((List.finRange n.dim).map (fun b1 =>
          C.mul (C.conj (chanOps f i b1 b2)) (chanOps f i b1 b2))))]
    rw [show sumL ((List.finRange m.dim).map (fun b2 => sumL ((chanList f).map (fun i =>
            sumL ((List.finRange n.dim).map (fun b1 =>
              C.mul (C.conj (chanOps f i b1 b2)) (chanOps f i b1 b2)))))))
        = sumL ((List.finRange m.dim).map (fun b2 => matId (Fin m.dim) b2 b2)) from
      sumL_map_congr (fun b2 _ => by rw [← chanTP f]; rfl)]
    rw [sumL_matId_diag]
    rw [mul4_swap (invDim m.dim) (invDim m.dim) (C.ofRat (m.dim : Rat)) (C.ofRat (m.dim : Rat)),
      dim_cancel m.dim hm, C.one_mul]

  /-- **THE LAM POINT**, as an action of CPM: the spread presentation read at the
  carrier's flat index (the carrier's cell is `Fin (dim B * dim A)`, so the
  product index is carried along `finProdFinEquiv`). -/
  noncomputable def lamPoint {m n : CPM} (f : m ⟶ n) :
      Mat (Fin 1) (Fin 1) → Mat (Fin (n.dim * m.dim)) (Fin (n.dim * m.dim)) :=
    fun ρ => chanApply (List.finRange 1) (kronElems (chanList f) (List.finRange m.dim))
      (fun r => matConj finProdFinEquiv (Equiv.refl (Fin 1)) (lamOps f r)) ρ

  /-- **THE LAM ROW'S ARROW**: the point is a channel `⟨1⟩ ⟶ ⟨dim B · dim A⟩`.
  Trace preservation is `lamOps_tp`, carried to the carrier's flat basis by
  `isTP_matConj` and the lane's own enumeration lemma — no new hypothesis. -/
  theorem lamPoint_isChannel {m n : CPM} (f : m ⟶ n) (hm : 0 < m.dim) :
      IsChannel (⟨1⟩ : CPM) ⟨n.dim * m.dim⟩ (lamPoint f) := by
    refine ⟨chanKappa f × Fin m.dim, kronElems (chanList f) (List.finRange m.dim),
      (fun r => matConj finProdFinEquiv (Equiv.refl (Fin 1)) (lamOps f r)),
      fun _ => rfl, ?_⟩
    rw [← kronElems_finRange_map_finProdFinEquiv n.dim m.dim]
    exact isTP_matConj (Equiv.refl (Fin 1)) finProdFinEquiv _ _ _ (lamOps_tp f hm)

  /-- **`lam`'s TABLE ROW**: the body's clause at the context `a :: []`
  (`objOfCtx [a] = objOf a`, DenoteObj §14) read at the cell `⟨dim a⟩ ⟶ ⟨dim b⟩`,
  and the row is the Choi POINT of that channel at the arrow type's carrier
  (`objOf (.arrow a b) = constFun (dim b · dim a)`, DenoteObj §13).

  THE GRAIN, stated: the body's channel is taken at the level-0 cell — the one
  rewrite `objOf_obj` (level-uniformity) licenses — because CPM's arrows are
  actions at ONE cell and a natural transformation out of a constant presheaf has
  a single component (§3's `constFun_component_rigid`). -/
  noncomputable def denote_lam {a b : Dcare.Ty}
      (body : (⟨dimOf a⟩ : CPM) ⟶ ⟨dimOf b⟩) (ha : 0 < dimOf a) :
      unitFun ⟶ objOf (.arrow a b) :=
    constPoint ⟨lamPoint body, lamPoint_isChannel body ha⟩

end Companion

