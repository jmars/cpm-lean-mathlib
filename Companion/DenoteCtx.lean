/-
  Companion/DenoteCtx.lean — S2b + S2c of the QGDT denotation campaign: WALL A,
  the CONTEXT side's coherence, and its lift to `[ℕᵒᵖ, CPM]`.

  THE PROBLEM WALL A NAMES (Companion/Denote.lean §3, measured by S2). The
  calculus's split rules (`pair`, `lete`, `cons`, `snoc`, and the structural
  `contr`/`weak`) conclude at `Γ ++ Δ` while their premises are typed at `Γ` and
  at `Δ` separately (dcare/lean/Dcare/Typing.lean:57-91). The context's clause
  `objOfCtx` (Companion/DenoteObj.lean §14) is a RIGHT-NESTED `tensorFunctor`
  fold with the line's last former bare, so `objOfCtx (Γ ++ Δ)` is not
  `tensorFunctor (objOfCtx Γ) (objOfCtx Δ)`: for `Γ = [a, b]`, `Δ = [c]` the
  left side is `a ⊗ (b ⊗ c)` and the tensor fold's cell is `(a ⊗ b) ⊗ c`. What
  is missing is a map

      ctxAppend Γ Δ : objOfCtx (Γ ++ Δ) ⟶ tensorFunctor (objOfCtx Γ) (objOfCtx Δ)

  assembled from the pointwise tensor's ASSOCIATOR, BRAID and UNITORS. `CPM` is
  a bare `Category` (Companion/CPMCat.lean:66, no `MonoidalCategory`), so none of
  the four is inherited: each is a REINDEXING of `Fin` along the `Nat` equality
  that says the two bracketings have the same dimension, and §1 below is the one
  primitive all four are instances of.

  WHAT THIS FILE SHIPS. §1 the reindexing channel `permChan` — its action, its TP
  witness and its composition law; §2 the four coherences as CHANNELS between the
  tensor's cells, TP by §1, with the braid's inverse law; §3 the context's
  dimension `ctxDim`, the level-uniformity of `objOfCtx`'s cell, and the append
  `ctxAppend` proved for EVERY pair of contexts by induction on the fold — the map
  the `pair`/`lete`/`cons`/`snoc` rows consume, at the grain where an arrow of
  `CPM` lives; plus §3's `denote_pair_act`, the `pair` row at that grain.

  WHAT S2c ADDS (§5-§13) — §4's price, PAID. §5 lemma (a): reindexing commutes
  with the Kronecker product. §6 lemma (b): the value cast the associator and the
  unitors use IS the mixed-radix reassociation — the three map forms the
  identities consume, proved by `Fin.ext` plus one forward reading of
  `finProdFinEquiv_val` (no division). §7 the Choi bookkeeping (the pointwise
  tensor at a matrix unit is the product of the two Choi forms; the flattened
  ring reads it through `finProdFinEquiv`). §8-§9 THE FOUR NATURALITY
  IDENTITIES: `assoc_nat`, `unitorL_nat`, `unitorR_nat`, `braid_nat` — §4's
  Kronecker-triple identity and its three siblings, PROVED, not assumed. §10 the
  natural transformations (`assocNT`, `unitorLNT`, `unitorRNT`, `braidNT`,
  `tensorFunctorMap`). §11 `ctxAppendNT`: Wall A's lift, natural BY CONSTRUCTION
  (the same recursion as §3's `ctxAppend`, at the functor-category grain, its
  naturality squares being §8-§9). §12 the ROWS: `denote_pair`, `denote_cons`,
  `denote_snoc` (the last two with the two `Model` channels S2b found they need,
  added to `Companion/Denote.lean`'s `Model`). §14 the DROPPED UNIT (the inverse
  of §10's `unitorRNT`, with its naturality) and the `lete` row, which needs no
  model channel: braid + associator when the body's trailing context is non-empty
  and the dropped unit on its boundary. §13 names what is still missing and why:
  `contr` a copy channel at an arbitrary dimension plus an inverse associator,
  `weak` a DISCARD channel on the head factor. Neither is faked.

  WHAT S5 ADDS (§15, and §2's `assocInv`). The INVERSE ASSOCIATOR: `assocInv`
  (the mirror reindexing), BOTH inverse laws, its Kraus-grain TP witness and its
  NATURALITY `assocInv_nat` — proved by conjugating §8's `assoc_nat` with the two
  inverse laws, so no coherence is assumed — then `assocInvNT`. THE TWO
  STRUCTURAL ROWS, which is §13's list closed: `denote_contr` (the copy
  `Model.contrChan` under the fold, then `assocInvNT` to re-nest
  `(A ⊗ A) ⊗ Γ` into `A ⊗ (A ⊗ Γ)`, then the premise's row) and `denote_weak`
  (the discard `Model.weakChan` on the head factor, then the premise's row). The
  piece §13 did not have: a cell-grain copy is a natural transformation only at a
  CONSTANT clause, and dcare's non-linearity gate is exactly what makes the head's
  clause constant — `objOf_eq_constFun_of_not_linear`, the unit whose shape is the
  gate itself. `weak` needs no gate: a partial trace is level-natural at every
  factor, so its row is stated for every `k`. The naturality of the two MODEL
  channels is NOT required and not claimed: they are parameters (like
  `genChan`/`redChan`/`consChan`/`snocChan` in `Companion/Denote.lean` §1), and
  what is proved here is that each row's composite IS an arrow of
  `[ℕᵒᵖ, CPM]` at the table's grain. -/
import Companion.Denote

open CategoryTheory

namespace Companion

  /-! ## 1. The reindexing channel

  `CPM`'s cells are dimensions and its arrows act on `Mat (Fin d) (Fin d)`. A
  bijection `e : Fin m ≃ Fin n` of two bases therefore acts on states
  (`matConj e e`), and that action IS a channel: one Kraus operator, the
  permutation matrix, whose columns are orthonormal. Every coherence below is
  this channel along a `Nat` equality (`Nat.mul_assoc`/`mul_comm`/`one_mul`/
  `mul_one`), so the whole of Wall A's cell-level content rests on this section. -/

  /-- The permutation matrix of a basis bijection: `K b a = 1` when `e a = b`. -/
  def permMat {m n : ℕ} (e : Fin m ≃ Fin n) : Mat (Fin n) (Fin m) :=
    fun b a => if e a = b then C.one else C.zero

  /-- The permutation matrix read at the preimage: `K (e a) a = 1`. -/
  theorem permMat_apply {m n : ℕ} (e : Fin m ≃ Fin n) (b : Fin n) (a : Fin m) :
      permMat e b a = if a = e.symm b then C.one else C.zero := by
    simp only [permMat]
    by_cases h : a = e.symm b
    · subst h; simp
    · rw [ite_eq_right h,
        ite_eq_right (fun (hh : e a = b) => h (by rw [← hh, Equiv.symm_apply_apply]))]

  /-- **The permutation matrix's sandwich is the reindexed state**: one Kraus
  operator conjugates by the permutation. -/
  theorem permMat_sandwich {m n : ℕ} (e : Fin m ≃ Fin n) (ρ : Mat (Fin m) (Fin m))
      (b b' : Fin n) :
      kSandwich (List.finRange m) (permMat e) ρ b b' = ρ (e.symm b) (e.symm b') := by
    rw [kSandwich_apply]
    have hnd := List.nodup_finRange m
    have hc : ∀ a : Fin m, a ∈ List.finRange m := fun a => List.mem_finRange a
    trans sumL ((List.finRange m).map (fun a' => sumL ((List.finRange m).map
      (fun a => C.mul (if a = e.symm b ∧ a' = e.symm b' then C.one else C.zero)
        (ρ a a')))))
    · refine sumL_map_congr (fun a' _ => ?_)
      refine sumL_map_congr (fun a _ => ?_)
      rw [permMat_apply e b a, permMat_apply e b' a']
      by_cases ha : a = e.symm b <;> by_cases hb : a' = e.symm b' <;>
        simp [ha, hb, C.conj_one, C.conj_zero, C.one_mul, C.zero_mul, C.mul_one, C.mul_zero]
    trans sumL ((List.finRange m).map (fun a => sumL ((List.finRange m).map
      (fun a' => C.mul (if a = e.symm b ∧ a' = e.symm b' then C.one else C.zero)
        (ρ a a')))))
    · exact sumL_comm (List.finRange m) (List.finRange m)
        (fun a' a => C.mul (if a = e.symm b ∧ a' = e.symm b' then C.one else C.zero) (ρ a a'))
    · exact sum_pair_ite (List.finRange m) hnd hc (e.symm b) (e.symm b') (fun a a' => ρ a a')

  /-- **The permutation matrix is TP**: `K†K = I` because its columns are the
  basis vectors, in the order the bijection sends them. -/
  theorem permMat_tp {m n : ℕ} (e : Fin m ≃ Fin n) :
      IsTP (List.finRange n) [()] (fun _ => permMat e) := by
    unfold IsTP tpSum
    funext a a'
    rw [List.map_singleton, sumL_cons, sumL_nil, C.add_zero]
    have hnd := List.nodup_finRange n
    have hc : ∀ b : Fin n, b ∈ List.finRange n := fun b => List.mem_finRange b
    trans sumL ((List.finRange n).map (fun b =>
      if b = e a then C.mul (C.conj (permMat e b a)) (permMat e b a') else C.zero))
    · refine sumL_map_congr (fun b _ => ?_)
      by_cases hb : b = e a
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb]
        show C.mul (C.conj (permMat e b a)) (permMat e b a') = C.zero
        rw [permMat_apply e b a,
          ite_eq_right (fun hh => hb (by rw [hh, Equiv.apply_symm_apply])), C.conj_zero, C.zero_mul]
    rw [sumL_map_ite (e a) (fun b => C.mul (C.conj (permMat e b a)) (permMat e b a'))
      (List.finRange n) hnd (hc (e a))]
    show C.mul (C.conj (permMat e (e a) a)) (permMat e (e a) a') = matId (Fin m) a a'
    rw [permMat_apply e (e a) a, permMat_apply e (e a) a']
    simp only [Equiv.symm_apply_apply, matId]
    by_cases h : a = a'
    · subst h; simp [C.conj_one, C.mul_one]
    · have h' : a' ≠ a := fun hh => h hh.symm
      simp [h, h', C.mul_zero]

  /-- **THE REINDEXING CHANNEL**: a state reindexed along a basis bijection. -/
  noncomputable def permChan {m n : ℕ} (e : Fin m ≃ Fin n) : (⟨m⟩ : CPM) ⟶ ⟨n⟩ :=
    ⟨fun ρ => matConj e e ρ,
     ⟨Unit, [()], fun _ => permMat e,
      fun ρ => by
        show matConj e e ρ = chanApply (List.finRange m) [()] (fun _ => permMat e) ρ
        rw [chanApply_singleton]
        funext b b'
        exact (permMat_sandwich e ρ b b').symm,
      permMat_tp e⟩⟩

  /-- The reindexing channel's action, read out. -/
  theorem permChan_val {m n : ℕ} (e : Fin m ≃ Fin n) (ρ : Mat (Fin m) (Fin m)) :
      (permChan e).val ρ = matConj e e ρ := rfl

  /-- **Reindexings compose**: the reindexing by `e` then by `f` is the
  reindexing by `e.trans f`. This is what makes every coherence law below pure
  bookkeeping on bijections instead of index arithmetic. -/
  theorem permChan_trans {m n r : ℕ} (e : Fin m ≃ Fin n) (f : Fin n ≃ Fin r) :
      permChan e ≫ permChan f = permChan (e.trans f) := by
    refine Subtype.ext ?_
    funext ρ
    show matConj f f (matConj e e ρ) = matConj (e.trans f) (e.trans f) ρ
    funext x y
    simp only [matConj, Equiv.symm_trans_apply]

  /-- The reindexing by the identity is the identity arrow. -/
  theorem permChan_refl (m : ℕ) : permChan (Equiv.refl (Fin m)) = 𝟙 (⟨m⟩ : CPM) := by
    refine Subtype.ext ?_
    funext ρ x y
    rfl

  /-! ## 2. The coherences as channels

  The four maps a monoidal structure on the pointwise tensor owes, each a
  reindexing of §1 along the `Nat` equality that says the two bracketings have
  the same dimension. The DIRECTIONS are fixed by §3's induction, which is where
  the fold's shape decides them:

  * `assocChan` — the step `a ⊗ (b ⊗ c) ⟶ (a ⊗ b) ⊗ c`, i.e. the right-nested
    fold read against the tensor of the two folds (the direction `Γ = T :: U ::
    rest` takes when it splits the rest off the head);
  * `unitorL` — the `unit` that `[]` denotes, put in FRONT (`Γ = []`);
  * `unitorR` — the same unit at the END, the `Δ = []` boundary the fold's
    "last former bare" creates;
  * `braidChan` — the swap the `lete` row needs (its body is typed at
    `b :: a :: Γ₂`, i.e. `B ⊗ (A ⊗ ·)`, while `t` supplies `A ⊗ B`). It is the
    one of the four that is NOT a value cast: the tensor's symmetry must move the
    radices, so it is the product-grain swap (`braidEquiv`), and the value cast
    is a DIFFERENT bijection (§2's finding). The row that spends it is §4's. -/

  /-- The associator: `a ⊗ (b ⊗ c) ⟶ (a ⊗ b) ⊗ c`, the value-preserving cast along
  `Nat.mul_assoc` — which is the product-grain reassociation too, because both
  mixed-radix forms carry the same digit weights up to `Nat.mul_comm` (see the
  braid's doc for what that buys and what it does not). -/
  noncomputable def assocChan (a b c : ℕ) :
      (⟨a * (b * c)⟩ : CPM) ⟶ ⟨a * b * c⟩ :=
    permChan (finCongr (Nat.mul_assoc a b c).symm)

  /-- **THE INVERSE ASSOCIATOR**: `(a ⊗ b) ⊗ c ⟶ a ⊗ (b ⊗ c)`, the inverse of
  §2's `assocChan` — the same reindexing read along `Nat.mul_assoc` the other way.
  It is what puts a split context's two parts BACK inside a longer fold
  (`(A ⊗ A) ⊗ Γ ⟶ A ⊗ (A ⊗ Γ)`, the `contr` row's route, §13's named gap), and
  its naturality is `assocInv_nat` (§15). -/
  noncomputable def assocInv (a b c : ℕ) :
      (⟨a * b * c⟩ : CPM) ⟶ ⟨a * (b * c)⟩ :=
    permChan (finCongr (Nat.mul_assoc a b c))

  /-- **The associator's inverse law, one way**: `assocChan ≫ assocInv = 𝟙`. -/
  theorem assocChan_assocInv (a b c : ℕ) :
      assocChan a b c ≫ assocInv a b c = 𝟙 (⟨a * (b * c)⟩ : CPM) := by
    show permChan (finCongr (Nat.mul_assoc a b c).symm) ≫
        permChan (finCongr (Nat.mul_assoc a b c)) = 𝟙 (⟨a * (b * c)⟩ : CPM)
    rw [permChan_trans]
    have h : (finCongr (Nat.mul_assoc a b c).symm).trans (finCongr (Nat.mul_assoc a b c))
        = Equiv.refl (Fin (a * (b * c))) := by
      refine Equiv.ext (fun x => ?_)
      apply Fin.ext
      simp [Equiv.trans_apply]
    rw [h, permChan_refl]

  /-- **The associator's inverse law, the other way**: `assocInv ≫ assocChan = 𝟙`.
  Both orders are needed: the first is what lets a composite through `assocChan`
  be undone, the second what lets `assocInv` be cancelled on the left. -/
  theorem assocInv_assocChan (a b c : ℕ) :
      assocInv a b c ≫ assocChan a b c = 𝟙 (⟨a * b * c⟩ : CPM) := by
    show permChan (finCongr (Nat.mul_assoc a b c)) ≫
        permChan (finCongr (Nat.mul_assoc a b c).symm) = 𝟙 (⟨a * b * c⟩ : CPM)
    rw [permChan_trans]
    have h : (finCongr (Nat.mul_assoc a b c)).trans (finCongr (Nat.mul_assoc a b c).symm)
        = Equiv.refl (Fin (a * b * c)) := by
      refine Equiv.ext (fun x => ?_)
      apply Fin.ext
      simp [Equiv.trans_apply]
    rw [h, permChan_refl]

  /-- **The inverse associator is trace-preserving at the lane's Kraus grain**:
  its presentation is the inverse permutation matrix, and `permMat_tp` is the
  lane's own witness. NOTE the grain: every arrow of `CPM` is a channel by TYPE
  (`Channel` is a subtype of `IsChannel`, Companion/CPMCat.lean:56), so this is
  the reindexing's presentation restated, not new mathematics — it is here so
  that "the inverse is a channel" is a name a later row can cite, not an
  assumption. -/
  theorem assocInv_tp (a b c : ℕ) :
      IsTP (List.finRange (a * (b * c))) [()]
        (fun _ => permMat (finCongr (Nat.mul_assoc a b c))) :=
    permMat_tp _

  /-- **The braid**: `a ⊗ b ⟶ b ⊗ a`, as the PRODUCT-GRAIN swap — carry the state
  to `Fin a × Fin b`, transpose the pair, and carry it back. NOT the
  value-preserving cast `finCongr (Nat.mul_comm a b)`: that map fixes every value
  (`4` goes to `4` in `Fin 6`) while the tensor's symmetry must send it to the
  value the swapped radices give (`4` goes to `3`), and the two bijections are
  PROVABLY different (`braid_cast_differ_at_2_3`). A value-cast braid would
  be a channel that typechecks and is not the coherence — the trap this section
  exists to record. The assoc and the unitors are luckier: their product-grain
  forms carry the same digit weights up to `Nat.mul_comm`,
  `(x.2 + n * x.1)` with `b * c` against `c * b`, so they AGREE with the value
  casts (spot-checked at `(2,2,3)`, `(2,3,2)`, `(3,2,3)` and at the unitors) —
  in general that agreement is §4's lemma (b), not assumed. -/
  noncomputable def braidEquiv (a b : ℕ) : Fin (a * b) ≃ Fin (b * a) :=
    (finProdFinEquiv (m := a) (n := b)).symm |>.trans
      (((Equiv.prodComm (Fin a) (Fin b))).trans (finProdFinEquiv (m := b) (n := a)))

  /-- The braid channel. -/
  noncomputable def braidChan (a b : ℕ) : (⟨a * b⟩ : CPM) ⟶ ⟨b * a⟩ :=
    permChan (braidEquiv a b)

  /-- `e.trans (e.symm.trans f) = f`, the step the braid's involution needs. -/
  theorem trans_symm_trans {α β γ : Type} (e : α ≃ β) (f : α ≃ γ) :
      e.trans (e.symm.trans f) = f := by
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

  /-- The product-grain swap twice is the identity. -/
  theorem prodComm_prodComm (a b : ℕ) :
      (Equiv.prodComm (Fin a) (Fin b)).trans (Equiv.prodComm (Fin b) (Fin a))
        = Equiv.refl (Fin a × Fin b) := by
    refine Equiv.ext (fun x => ?_)
    obtain ⟨x1, x2⟩ := x
    rfl

  /-- The braid's bijection is its own inverse. -/
  theorem braidEquiv_trans (a b : ℕ) :
      (braidEquiv a b).trans (braidEquiv b a) = Equiv.refl (Fin (a * b)) := by
    have hmid : (Equiv.prodComm (Fin a) (Fin b)).trans
        ((Equiv.prodComm (Fin b) (Fin a)).trans (finProdFinEquiv (m := a) (n := b)))
        = finProdFinEquiv (m := a) (n := b) := by
      rw [← Equiv.trans_assoc, prodComm_prodComm, Equiv.refl_trans]
    simp only [braidEquiv, Equiv.trans_assoc]
    rw [trans_symm_trans]
    rw [hmid, Equiv.symm_trans_self]

  /-- The left unitor: `a ⟶ 1 ⊗ a` — the `unit` that `[]` denotes, inserted in
  front of the fold. -/
  noncomputable def unitorL (a : ℕ) : (⟨a⟩ : CPM) ⟶ ⟨1 * a⟩ :=
    permChan (finCongr (Nat.one_mul a).symm)

  /-- The right unitor: `a ⟶ a ⊗ 1` — the boundary case `Δ = []`. -/
  noncomputable def unitorR (a : ℕ) : (⟨a⟩ : CPM) ⟶ ⟨a * 1⟩ :=
    permChan (finCongr (Nat.mul_one a).symm)

  /-- **THE FINDING, as a witness**: in `Fin 6` the value-preserving cast along
  `Nat.mul_comm 2 3` fixes `4` while the product-grain swap sends it to `3`, so
  the two bijections differ — the reason `braidChan` is the radix swap. -/
  theorem braid_cast_differ_at_2_3 :
      (finCongr (Nat.mul_comm 2 3) (4 : Fin 6)) ≠ (braidEquiv 2 3 (4 : Fin 6)) := by
    decide

  /-- The product-grain swap's value at the witness: `4` goes to `3`. -/
  theorem braidEquiv_val_2_3 : (braidEquiv 2 3 (4 : Fin 6) : Fin 6).val = 3 := rfl

  /-- **The braid is its own inverse** — the one coherence identity of §2 that is
  not a definitional equality, and the check that §1's composition law really is
  enough for the hexagon-style laws: the swap twice is the identity arrow. -/
  theorem braidChan_braid (a b : ℕ) :
      braidChan a b ≫ braidChan b a = 𝟙 (⟨a * b⟩ : CPM) := by
    rw [braidChan, braidChan, permChan_trans, braidEquiv_trans, permChan_refl]

  /-! ## 3. The context's dimension and the append at the action grain -/

  /-- **The context's dimension**: the fold's cell, read once. The definition is
  the dimension of `objOfCtx`'s clause (DenoteObj §14) with `1` at the empty
  line and the last former bare. -/
  noncomputable def ctxDim : List Dcare.Ty → ℕ
    | [] => 1
    | [T] => dimOf T
    | T :: U :: rest => dimOf T * ctxDim (U :: rest)

  /-- The empty context's cell is the unit's. -/
  theorem ctxDim_nil : ctxDim [] = 1 := rfl

  /-- A one-hypothesis context's cell is that type's. -/
  theorem ctxDim_singleton (T : Dcare.Ty) : ctxDim [T] = dimOf T := rfl

  /-- A longer context's cell is the head's cell times the rest's. -/
  theorem ctxDim_cons_cons (T U : Dcare.Ty) (rest : List Dcare.Ty) :
      ctxDim (T :: U :: rest) = dimOf T * ctxDim (U :: rest) := rfl

  /-- **Every level of the context's clause is `ctxDim`** — the level-uniformity
  that makes §3's append an action-grain statement. Proved by the definition's
  own case split (`[T]` bare, hence the second `cases`). -/
  theorem objOfCtx_obj (Γ : List Dcare.Ty) (n : ℕᵒᵖ) :
      (objOfCtx Γ).obj n = (⟨ctxDim Γ⟩ : CPM) := by
    induction Γ with
    | nil => rfl
    | cons T Γ ih =>
        cases Γ with
        | nil => exact objOf_obj T n
        | cons U rest =>
            show tensorObj ((objOf T).obj n) ((objOfCtx (U :: rest)).obj n)
              = (⟨dimOf T * ctxDim (U :: rest)⟩ : CPM)
            rw [objOf_obj, ih]

  /-- **THE APPEND AT THE ACTION GRAIN**: the split map
  `objOfCtx (Γ ++ Δ) ⟶ objOfCtx Γ ⊗ objOfCtx Δ`, for EVERY pair of contexts, by
  induction on `Γ`.

  The induction is the fold's own shape and it is where §2's directions come
  from: the `cons` case walks into the fold and spends the ASSOCIATOR, `Γ = []`
  spends the LEFT unitor and `Δ = []` the RIGHT one. Nothing is hypothesised and
  nothing is left open at this grain. -/
  noncomputable def ctxAppend : (Γ Δ : List Dcare.Ty) →
      (⟨ctxDim (Γ ++ Δ)⟩ : CPM) ⟶ ⟨ctxDim Γ * ctxDim Δ⟩
    | [], Δ => unitorL (ctxDim Δ)
    | [T], [] => unitorR (dimOf T)
    | [T], U :: rest => 𝟙 (⟨dimOf T * ctxDim (U :: rest)⟩ : CPM)
    | T :: U :: rest, Δ =>
        kronArrow (𝟙 (⟨dimOf T⟩ : CPM)) (ctxAppend (U :: rest) Δ) ≫
          assocChan (dimOf T) (ctxDim (U :: rest)) (ctxDim Δ)

  /-- The append at the empty left context is the left unitor. -/
  theorem ctxAppend_nil (Δ : List Dcare.Ty) :
      ctxAppend [] Δ = unitorL (ctxDim Δ) := rfl

  /-- The append at the empty RIGHT context is the right unitor — the boundary
  the fold's "last former bare" creates. -/
  theorem ctxAppend_singleton_nil (T : Dcare.Ty) :
      ctxAppend [T] [] = unitorR (dimOf T) := rfl

  /-- The append's single-hypothesis case against a long context is the
  identity: `[T] ++ (U :: rest)` and `[T] ⊗ (U :: rest)` ARE the same cell. -/
  theorem ctxAppend_singleton_cons (T U : Dcare.Ty) (rest : List Dcare.Ty) :
      ctxAppend [T] (U :: rest) = 𝟙 (⟨dimOf T * ctxDim (U :: rest)⟩ : CPM) := rfl

  /-- **The append's induction step, read as the associator over the head** —
  the shape every `cons`-shaped context split takes. -/
  theorem ctxAppend_cons_cons (T U : Dcare.Ty) (rest Δ : List Dcare.Ty) :
      ctxAppend (T :: U :: rest) Δ =
        kronArrow (𝟙 (⟨dimOf T⟩ : CPM)) (ctxAppend (U :: rest) Δ) ≫
          assocChan (dimOf T) (ctxDim (U :: rest)) (ctxDim Δ) := rfl

  /-- **THE `pair` ROW AT THE ACTION GRAIN.** `Typed E (.pair l r) (.tensor a b)`
  with `hl : Typed Γ l a`, `hr : Typed Δ r b` and `hs : Γ ++ Δ = E`
  (dcare/lean/Dcare/Typing.lean:60-62). At the action grain the row is exactly
  the append composed with the tensor of the two premises' arrows — the
  composition `Denote.lean` §3's WALL A paragraph says the row is, and nothing
  else is used: no `Model` field, no coherence beyond §2's. (The equality
  `hs : Γ ++ Δ = E` is what carries it to `E`; at this grain the row is stated at
  the append's own context, which is the same thing read once.) -/
  noncomputable def denote_pair_act (a b : Dcare.Ty) (Γ Δ : List Dcare.Ty)
      (hl : (⟨ctxDim Γ⟩ : CPM) ⟶ ⟨dimOf a⟩)
      (hr : (⟨ctxDim Δ⟩ : CPM) ⟶ ⟨dimOf b⟩) :
      (⟨ctxDim (Γ ++ Δ)⟩ : CPM) ⟶ ⟨dimOf (.tensor a b)⟩ :=
    ctxAppend Γ Δ ≫ kronArrow hl hr

  /-! ## 4. What S2b recorded as missing: the lift to `[ℕᵒᵖ, CPM]`

  NOTE (S2c): this section is S2b's statement of the open problem, kept as the
  record of what was priced. §5-§11 below PAY it — the two lemmas (a) and (b) are
  §5 and §6, the four identities are §8-§9, and `ctxAppendNT` is §11. The
  paragraph that says the lift "is not proved here" is S2b's status, not this
  file's.

  A row of the term table is an arrow of the functor category `[ℕᵒᵖ, CPM]`
  (`Denote.lean`'s rows are natural transformations). `ctxAppend` above is an
  arrow of `CPM`. The lift is a natural transformation

      ctxAppendNT Γ Δ : objOfCtx (Γ ++ Δ) ⟶ tensorFunctor (objOfCtx Γ) (objOfCtx Δ)

  whose component at every level is `ctxAppend Γ Δ` read through §3's
  `objOfCtx_obj` (the two cells are equal at every level, so the component is
  forced and the ONLY content is naturality).

  Naturality is ONE identity of the GENERAL form, and it is the identity the
  whole of Wall A's remaining cost reduces to (S2 predicted its shape as a
  "Kronecker-triple identity"). For arrows `A : m ⟶ M`, `B : p ⟶ P`,
  `D : q ⟶ Q` of `CPM`:

      kronArrow A (kronArrow B D) ≫ assocChan M P Q
        = assocChan m p q ≫ kronArrow (kronArrow A B) D

  and the two unitors' and the braid's versions (`A ≫ unitorL M = unitorL m ≫
  kronArrow (𝟙 ⟨1⟩) A`, and `kronArrow A B ≫ braidChan M P = braidChan m p ≫
  kronArrow B A`). Each is TRUE — both sides are the same Kronecker tower of the
  three chosen presentations, read through the same `Nat` equality — and each is
  proved from TWO lemmas this file does not have:

  (a) **Kronecker commutes with reindexing**: `matConj (eA.prodCongr eB)
      (eA.prodCongr eB) (kron X Y) = kron (matConj eA eA X) (matConj eB eB Y)`.
      Entrywise by `C.mul`'s definition; the same shape as S0's `berg` family.
  (b) **the two enumerations agree**: the reindexing `Fin (a*(b*c)) ≃
      Fin ((a*b)*c)` of §2 must be shown equal to the mixed-radix reassociation
      of `finProdFinEquiv` (mathlib's `Fin m × Fin n ≃ Fin (m*n)`, whose `toFun`
      is `j + n*i`). SPOT-CHECKED TRUE (and it is why §2's associator may be the
      value cast at all): the two agree at `(2,2,3)`, `(2,3,2)`, `(3,2,3)` and at
      both unitors, by `decide` over every value. The BRAID needs no such lemma:
      §2 builds it as the product-grain swap in the first place, because the
      value cast there is a DIFFERENT bijection (`braid_cast_differ_at_2_3`). This is `Equiv.ext` + `Fin.ext` + the divisibility-free
      arithmetic `k + h*(j + g*i) = k + h*j + (g*h)*i`, i.e. `ring` on `ℕ`
      after the `Nat.mul_comm` that moves `g*h` to `h*g`. (a)+(b) then contract
      the two `chanApply`s over the same three-fold Kraus product with
      `sumL_comm`, exactly as S1c's `sum_choi_factor` contracted the two-fold
      case for `mcomp`.

  WHY NOT JUST ASSUME IT. Assuming naturality would make `ctxAppendNT` a natural
  transformation only by hypothesis, and every row built on it would then be a
  theorem about a HYPOTHETICAL coherence — the same failure mode `Denote.lean` §3
  names for `pair ↦ pair_tp`. So it is stated here as a claim to be proved, not
  as a field, an axiom or a hypothesis, and no theorem of this file depends on
  it. The next unit is (a)+(b)+the three identities; with those, `ctxAppendNT`,
  the `pair` row as a natural transformation, and then `lete` (which needs only
  the braid on top of the same three) follow mechanically.

  ALSO NOT HERE (named, not implied): the `cons`/`snoc` rows need a MODEL channel
  each (`content ⊗ ▷stream ⟶ stream`, `trace ⊗ content ⟶ trace`) exactly as
  `gen`/`red`/`obj`/`terminate` do in `Denote.lean` §1 — that is a model
  parameter, not a coherence, and it is not added here because adding a field to
  `Model` is a table-level decision, not this unit's. And `contr`/`weak` need
  contraction (`k ⊗ k ⟶ k`, the lane's copy channel at an arbitrary dimension,
  TP and not unital — `copy_not_unital`) and the unitor respectively; the
  unitor is §2's, the copy channel is not built here. -/

  /-! ## 5. Lemma (a): reindexing commutes with the Kronecker product

  §4's claim (a). A level bijection on each factor reindexes a Kronecker product
  factor by factor: no sum is rearranged, because `kron` is a product of entries
  and `matConj` moves indices only. This is the half of §4's price that is
  entrywise arithmetic — it is what lets a Kraus list built out of Kroneckers be
  carried along a product bijection (`chanApply_matConj`, S0). -/

  /-- **Reindexing commutes with the Kronecker product.** -/
  theorem matConj_prodCongr_kron {α β γ δ α' β' γ' δ' : Type}
      (eA : α ≃ α') (eB : γ ≃ γ') (fA : β ≃ β') (fB : δ ≃ δ')
      (X : Mat α β) (Y : Mat γ δ) :
      matConj (eA.prodCongr eB) (fA.prodCongr fB) (kron X Y)
        = kron (matConj eA fA X) (matConj eB fB Y) := by
    funext p q
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only [matConj, kron, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map]

  /-- **A matrix unit transports along a bijection** — the step every Choi-form
  computation of §7 makes on its input. -/
  theorem matConj_matUnit {α β : Type} [DecidableEq α] [DecidableEq β]
      (e : α ≃ β) (a a' : α) :
      matConj e e (matUnit a a') = matUnit (e a) (e a') := by
    funext x y
    show (if e.symm x = a ∧ e.symm y = a' then C.one else C.zero)
      = (if x = e a ∧ y = e a' then C.one else C.zero)
    by_cases hx : x = e a <;> by_cases hy : y = e a'
    · rw [hx, hy, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp
    · have hx' : e.symm x = a := by rw [hx, Equiv.symm_apply_apply]
      have hy' : e.symm y ≠ a' := fun h => hy (by rw [← h, Equiv.apply_symm_apply])
      simp [hx, hy, hy']
    · have hx' : e.symm x ≠ a := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
      have hy' : e.symm y = a' := by rw [hy, Equiv.symm_apply_apply]
      simp [hx, hy, hx']
    · have hx' : e.symm x ≠ a := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
      have hy' : e.symm y ≠ a' := fun h => hy (by rw [← h, Equiv.apply_symm_apply])
      simp [hx, hy, hx', hy']

  /-! ## 6. Lemma (b): the value cast IS the mixed-radix reassociation

  §4's claim (b), in the form the naturality identities of §7 consume. The
  associator's channel is the VALUE-PRESERVING cast `finCongr (Nat.mul_assoc a b
  c).symm`; the tensor's own index bookkeeping walks into the two mixed-radix
  decompositions of `Fin ((a*b)*c)` and `Fin (a*(b*c))`, whose digits agree only
  because the two radices commute (`(b*c)*i` against `c*(b*i)`).

  Each lemma below is `Fin.ext` plus ONE reading of `finProdFinEquiv`'s forward
  value formula (`finProdFinEquiv_val`, DenoteObj §6) — no division: the claim is
  stated as a PAIR equality along the reverse map, so the proof only has to
  evaluate the forward map at the digits the other bracketing names. -/

  /-- **Lemma (b) for the associator**: for an index of the right-nested cell, the
  mixed-radix decomposition it has and the one `(a*b)*c`'s bracketing gives its
  value-cast agree digit by digit. This is §4's (b), stated in the map form the
  naturality identity of §7 rewrites with. -/
  theorem assoc_symm_eq {a b c : ℕ} (W : Fin (a * (b * c))) :
      (finProdFinEquiv (m := a) (n := b * c)).symm W
        = (((finProdFinEquiv (m := a) (n := b)).symm
              ((finProdFinEquiv (m := a * b) (n := c)).symm
                (finCongr (Nat.mul_assoc a b c).symm W)).1).1,
            finProdFinEquiv (m := b) (n := c)
              (((finProdFinEquiv (m := a) (n := b)).symm
                ((finProdFinEquiv (m := a * b) (n := c)).symm
                  (finCongr (Nat.mul_assoc a b c).symm W)).1).2,
               ((finProdFinEquiv (m := a * b) (n := c)).symm
                (finCongr (Nat.mul_assoc a b c).symm W)).2)) := by
    set p := (finProdFinEquiv (m := a * b) (n := c)).symm
      (finCongr (Nat.mul_assoc a b c).symm W) with hp
    set q := (finProdFinEquiv (m := a) (n := b)).symm p.1 with hq
    have hpv : (finCongr (Nat.mul_assoc a b c).symm W : Fin (a * b * c))
        = finProdFinEquiv (m := a * b) (n := c) (p.1, p.2) :=
      (Equiv.apply_symm_apply _ _).symm
    have hqv : p.1 = finProdFinEquiv (m := a) (n := b) (q.1, q.2) :=
      (Equiv.apply_symm_apply _ p.1).symm
    have hW : (W : ℕ) = (p.2.val + c * q.2.val) + (b * c) * q.1.val := by
      have hcast : ((finCongr (Nat.mul_assoc a b c).symm W : Fin (a * b * c)) : ℕ) = (W : ℕ) := by
        rw [finCongr_apply]
        exact Fin.val_cast _ _
      rw [← hcast, hpv, finProdFinEquiv_val, hqv, finProdFinEquiv_val, Nat.mul_add,
        Nat.mul_left_comm c b]
      ac_rfl
    refine (Equiv.symm_apply_eq (finProdFinEquiv (m := a) (n := b * c))).mpr ?_
    apply Fin.ext
    rw [finProdFinEquiv_val, finProdFinEquiv_val]
    exact hW

  /-- **Lemma (b) for the left unitor**: `Fin (1*a)` decomposes into
  `Fin 1 × Fin a` with the digit `0` in front, and the value cast is that map. -/
  theorem unitorL_symm_eq {a : ℕ} (W : Fin (1 * a)) :
      (finProdFinEquiv (m := 1) (n := a)).symm W
        = ((0 : Fin 1), finCongr (Nat.one_mul a) W) := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    apply Fin.ext
    have hcast : ((finCongr (Nat.one_mul a) W : Fin a) : ℕ) = (W : ℕ) := by
      rw [finCongr_apply]
      exact Fin.val_cast _ _
    rw [finProdFinEquiv_val, hcast]
    show ((W : ℕ)) + a * ((0 : Fin 1) : ℕ) = (W : ℕ)
    rw [Fin.val_zero, Nat.mul_zero, Nat.add_zero]

  /-- **Lemma (b) for the right unitor**: `Fin (a*1)` decomposes into
  `Fin a × Fin 1` with the digit `0` at the end — the `Δ = []` boundary. -/
  theorem unitorR_symm_eq {a : ℕ} (W : Fin (a * 1)) :
      (finProdFinEquiv (m := a) (n := 1)).symm W
        = (finCongr (Nat.mul_one a) W, (0 : Fin 1)) := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    apply Fin.ext
    have hcast : ((finCongr (Nat.mul_one a) W : Fin a) : ℕ) = (W : ℕ) := by
      rw [finCongr_apply]
      exact Fin.val_cast _ _
    rw [finProdFinEquiv_val, hcast, Fin.val_zero, Nat.zero_add, Nat.one_mul]

  /-! ## 7. The Choi form of the Kronecker arrow

  §2's coherences act on the tensor's cells, and §7's naturality identities are
  computed at MATRIX UNITS: an arrow's four-index Choi form is its action at the
  units (`choi_eq_action`, DenoteObj §9), so two composites agree as soon as
  their Choi forms do, and by `action_apply` they then agree on every state.

  The two lemmas here are the Choi bookkeeping: the pointwise tensor's Choi form
  at a matrix unit is the PRODUCT of the two factors' (`choi_prodAct`, from
  S1c's `choi_kron` and the projection collapse `sum_pair_ite`), and the
  flattened ring the tensor has to live on reads it through `finProdFinEquiv`
  (`choi_kronArrow`). -/

  /-- The product enumeration of two nodup, complete enumerations is nodup. -/
  theorem kronElems_nodup {α γ : Type} [DecidableEq α] (as : List α) (bs : List γ)
      (ha : as.Nodup) (hb : bs.Nodup) : (kronElems as bs).Nodup := by
    induction as with
    | nil => simp [kronElems]
    | cons a as ih =>
        rw [kronElems, List.flatMap_cons]
        have h1 : (bs.map (fun c => (a, c))).Nodup :=
          hb.map (fun c c' h => (Prod.mk.injEq _ _ _ _ ▸ h).2)
        have h2 : (kronElems as bs).Nodup := ih (List.nodup_cons.mp ha).2
        rw [List.nodup_append]
        refine ⟨h1, h2, ?_⟩
        intro p hp q hq heq
        obtain ⟨c, _hc, rfl⟩ := List.mem_map.mp hp
        obtain ⟨a', ha', hq'⟩ := List.mem_flatMap.mp hq
        obtain ⟨c', _hc', rfl⟩ := List.mem_map.mp hq'
        exact (List.nodup_cons.mp ha).1 ((Prod.mk.injEq _ _ _ _ ▸ heq).1 ▸ ha')

  /-- The product enumeration is complete whenever both factors are. -/
  theorem kronElems_complete {α γ : Type} (as : List α) (bs : List γ)
      (ha : ∀ a, a ∈ as) (hb : ∀ c, c ∈ bs) : ∀ p : α × γ, p ∈ kronElems as bs := by
    intro p
    obtain ⟨a, c⟩ := p
    exact List.mem_flatMap.mpr ⟨a, ha a, List.mem_map.mpr ⟨c, hb c, rfl⟩⟩

  /-- **The pointwise tensor at a matrix unit is the product of the two Choi
  forms** — the entry formula every §8 identity is read off. -/
  theorem choi_prodAct {m M p P : CPM} (f : m ⟶ M) (g : p ⟶ P)
      (P0 P0' : Fin m.dim × Fin p.dim) (b b' : Fin M.dim) (d d' : Fin P.dim) :
      prodAct f g (matUnit P0 P0') (b, d) (b', d')
        = C.mul (choi (chanList f) (chanOps f) b b' P0.1 P0'.1)
                (choi (chanList g) (chanOps g) d d' P0.2 P0'.2) := by
    rw [prodAct, chanApply_apply]
    trans sumL ((kronElems (List.finRange m.dim) (List.finRange p.dim)).map (fun Q =>
      sumL ((kronElems (List.finRange m.dim) (List.finRange p.dim)).map (fun Q' =>
        C.mul (if Q = P0 ∧ Q' = P0' then C.one else C.zero)
          (C.mul (choi (chanList f) (chanOps f) b b' Q.1 Q'.1)
                 (choi (chanList g) (chanOps g) d d' Q.2 Q'.2))))))
    · refine sumL_map_congr (fun Q _ => sumL_map_congr (fun Q' _ => ?_))
      rw [choi_kron]
      exact C.mul_comm _ _
    · exact sum_pair_ite (kronElems (List.finRange m.dim) (List.finRange p.dim))
        (kronElems_nodup _ _ (List.nodup_finRange _) (List.nodup_finRange _))
        (kronElems_complete _ _ (fun a => List.mem_finRange a) (fun c => List.mem_finRange c))
        P0 P0' (fun Q Q' => C.mul (choi (chanList f) (chanOps f) b b' Q.1 Q'.1)
          (choi (chanList g) (chanOps g) d d' Q.2 Q'.2))

  /-- **The flattened Kronecker arrow's Choi form**, read through
  `finProdFinEquiv` on both sides: the tensor of two channels is the product of
  their Choi forms at the pair decompositions. -/
  theorem choi_kronArrow {m M p P : CPM} (f : m ⟶ M) (g : p ⟶ P)
      (Z Z' : Fin (M.dim * P.dim)) (Y Y' : Fin (m.dim * p.dim)) :
      choi (chanList (kronArrow f g)) (chanOps (kronArrow f g)) Z Z' Y Y'
        = C.mul (choi (chanList f) (chanOps f)
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z).1
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z').1
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y).1
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y').1)
          (choi (chanList g) (chanOps g)
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z).2
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z').2
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y).2
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y').2) := by
    calc choi (chanList (kronArrow f g)) (chanOps (kronArrow f g)) Z Z' Y Y'
        = (kronArrow f g).val (matUnit Y Y') Z Z' := choi_eq_action (kronArrow f g) Z Z' Y Y'
      _ = matConj (finProdFinEquiv (m := M.dim) (n := P.dim))
            (finProdFinEquiv (m := M.dim) (n := P.dim))
            (prodAct f g (matConj (finProdFinEquiv (m := m.dim) (n := p.dim)).symm
              (finProdFinEquiv (m := m.dim) (n := p.dim)).symm (matUnit Y Y'))) Z Z' := by
            rw [kronArrow_prodAct]
      _ = prodAct f g (matConj (finProdFinEquiv (m := m.dim) (n := p.dim)).symm
              (finProdFinEquiv (m := m.dim) (n := p.dim)).symm (matUnit Y Y'))
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z)
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z') := rfl
      _ = prodAct f g (matUnit ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y)
              ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y'))
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z)
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z') := by
            have hmu : matConj (finProdFinEquiv (m := m.dim) (n := p.dim)).symm
                (finProdFinEquiv (m := m.dim) (n := p.dim)).symm (matUnit Y Y')
                = matUnit ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y)
                    ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y') :=
              matConj_matUnit _ _ _
            rw [hmu]
      _ = C.mul (choi (chanList f) (chanOps f)
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z).1
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z').1
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y).1
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y').1)
          (choi (chanList g) (chanOps g)
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z).2
            ((finProdFinEquiv (m := M.dim) (n := P.dim)).symm Z').2
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y).2
            ((finProdFinEquiv (m := m.dim) (n := p.dim)).symm Y').2) := by
            exact choi_prodAct f g _ _ _ _ _ _

  /-! ## 8. The naturality identities of §4

  §4's three identities, at the action grain, each proved by comparing the two
  composites' Choi forms at matrix units (§7) and reading the index agreement off
  §6. `assoc_nat` is §4's general form for the ASSOCIATOR —

      kronArrow A (kronArrow B D) ≫ assocChan M P Q
        = assocChan m p q ≫ kronArrow (kronArrow A B) D

  and `braid_nat` / `unitorL_nat` / `unitorR_nat` are the braid's and the two
  unitors' statements. These are the naturality squares of §9's natural
  transformations, and `ctxAppendNT` is then natural BY CONSTRUCTION. -/

  /-- The permutation channel's Choi form — a projection onto the transported
  index, which is what makes every reindexing a "delta" in §8's computations. -/
  theorem choi_permChan {m n : ℕ} (e : Fin m ≃ Fin n) (Z Z' : Fin n) (X X' : Fin m) :
      choi (chanList (permChan e)) (chanOps (permChan e)) Z Z' X X'
        = if e X = Z ∧ e X' = Z' then C.one else C.zero := by
    rw [choi_eq_action]
    show matConj e e (matUnit X X') Z Z' = _
    rw [matConj_matUnit]
    show (if Z = e X ∧ Z' = e X' then C.one else C.zero) = _
    by_cases h : Z = e X ∧ Z' = e X'
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h ⟨hh.1.symm, hh.2.symm⟩)]

  /-- The double value cast collapses — the step that reads §6's lemma (b) at the
  index the associator's channel produces. -/
  theorem finCongr_trans_symm {a b c : ℕ} (Z : Fin (a * b * c)) :
      finCongr (Nat.mul_assoc a b c).symm (finCongr (Nat.mul_assoc a b c) Z) = Z := by
    apply Fin.ext
    rw [finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]

  /-- **Lemma (b) at the associator's channel**: the index the composite sees on
  its target, decomposed the `(a*b)*c` way, splits into the triple the mixed
  radices give. -/
  theorem assoc_cast_eq {a b c : ℕ} (Z : Fin (a * b * c)) :
      (finProdFinEquiv (m := a) (n := b * c)).symm (finCongr (Nat.mul_assoc a b c) Z)
        = (((finProdFinEquiv (m := a) (n := b)).symm
              ((finProdFinEquiv (m := a * b) (n := c)).symm Z).1).1,
            finProdFinEquiv (m := b) (n := c)
              (((finProdFinEquiv (m := a) (n := b)).symm
                ((finProdFinEquiv (m := a * b) (n := c)).symm Z).1).2,
               ((finProdFinEquiv (m := a * b) (n := c)).symm Z).2)) := by
    rw [assoc_symm_eq, finCongr_trans_symm]

  /-- The first component of the target split. -/
  theorem assoc_split_fst {a b c : ℕ} (Z : Fin (a * b * c)) :
      ((finProdFinEquiv (m := a) (n := b * c)).symm
          (finCongr (Nat.mul_assoc a b c) Z)).1
        = ((finProdFinEquiv (m := a) (n := b)).symm
            ((finProdFinEquiv (m := a * b) (n := c)).symm Z).1).1 := by
    rw [assoc_cast_eq]

  /-- The second-level first component of the target split. -/
  theorem assoc_split_snd_fst {a b c : ℕ} (Z : Fin (a * b * c)) :
      ((finProdFinEquiv (m := b) (n := c)).symm
          ((finProdFinEquiv (m := a) (n := b * c)).symm
            (finCongr (Nat.mul_assoc a b c) Z)).2).1
        = ((finProdFinEquiv (m := a) (n := b)).symm
            ((finProdFinEquiv (m := a * b) (n := c)).symm Z).1).2 := by
    rw [assoc_cast_eq, Equiv.symm_apply_apply]

  /-- The second-level second component of the target split. -/
  theorem assoc_split_snd_snd {a b c : ℕ} (Z : Fin (a * b * c)) :
      ((finProdFinEquiv (m := b) (n := c)).symm
          ((finProdFinEquiv (m := a) (n := b * c)).symm
            (finCongr (Nat.mul_assoc a b c) Z)).2).2
        = ((finProdFinEquiv (m := a * b) (n := c)).symm Z).2 := by
    rw [assoc_cast_eq, Equiv.symm_apply_apply]

  /-- A reindexing channel's action, read out at an index pair. -/
  theorem permChan_val_apply {m n : ℕ} (e : Fin m ≃ Fin n) (X : Mat (Fin m) (Fin m))
      (Z Z' : Fin n) : (permChan e).val X Z Z' = X (e.symm Z) (e.symm Z') := rfl

  /-- **§4's associator identity**: the tensor of a channel with a tensor of two
  channels commutes with the associator — `(A ⊗ (B ⊗ D)) ≫ α = α ≫ ((A ⊗ B) ⊗ D)`.

  Proved by comparing the two composites' Choi forms at matrix units (§7): both
  are the same product of the three arrows' Choi entries, and the only content is
  that the two mixed-radix decompositions of the target index agree (§6's lemma
  (b) at `assoc_split_*`) and likewise on the source. -/
  theorem assoc_nat {m M p P q Q : CPM} (A : m ⟶ M) (B : p ⟶ P) (D : q ⟶ Q) :
      kronArrow A (kronArrow B D) ≫ assocChan M.dim P.dim Q.dim
        = assocChan m.dim p.dim q.dim ≫ kronArrow (kronArrow A B) D := by
    have hesM : (finCongr (Nat.mul_assoc M.dim P.dim Q.dim).symm).symm
        = finCongr (Nat.mul_assoc M.dim P.dim Q.dim) := by
      rw [finCongr_symm]
    have hasM : ∀ (Y Y' : Fin (m.dim * (p.dim * q.dim))),
        (assocChan m.dim p.dim q.dim).val (matUnit Y Y')
          = matUnit ((finCongr (Nat.mul_assoc m.dim p.dim q.dim).symm) Y)
              ((finCongr (Nat.mul_assoc m.dim p.dim q.dim).symm) Y') := by
      intro Y Y'
      simp only [assocChan, permChan]
      exact matConj_matUnit _ _ _
    have hchoi : ∀ (Z Z' : Fin (M.dim * P.dim * Q.dim))
        (Y Y' : Fin (m.dim * (p.dim * q.dim))),
        choi (chanList (kronArrow A (kronArrow B D) ≫ assocChan M.dim P.dim Q.dim))
          (chanOps (kronArrow A (kronArrow B D) ≫ assocChan M.dim P.dim Q.dim)) Z Z' Y Y'
        = choi (chanList (assocChan m.dim p.dim q.dim ≫ kronArrow (kronArrow A B) D))
          (chanOps (assocChan m.dim p.dim q.dim ≫ kronArrow (kronArrow A B) D)) Z Z' Y Y' := by
      intro Z Z' Y Y'
      conv_lhs =>
        rw [choi_eq_action, channel_comp_apply]
        simp only [assocChan, permChan, matConj]
        rw [hesM]
        rw [← choi_eq_action (kronArrow A (kronArrow B D))
          (finCongr (Nat.mul_assoc M.dim P.dim Q.dim) Z)
          (finCongr (Nat.mul_assoc M.dim P.dim Q.dim) Z') Y Y']
        rw [choi_kronArrow (f := A) (g := kronArrow B D)]
        rw [choi_kronArrow (f := B) (g := D)]
        rw [assoc_split_fst (Z := Z), assoc_split_snd_fst (Z := Z),
          assoc_split_snd_snd (Z := Z), assoc_split_fst (Z := Z'),
          assoc_split_snd_fst (Z := Z'), assoc_split_snd_snd (Z := Z')]
        rw [assoc_symm_eq (W := Y), assoc_symm_eq (W := Y')]
        simp only [Prod.fst, Prod.snd, Equiv.symm_apply_apply]
      conv_rhs =>
        rw [choi_eq_action, channel_comp_apply]
        rw [hasM Y Y']
        rw [← choi_eq_action (kronArrow (kronArrow A B) D) Z Z'
          (finCongr (Nat.mul_assoc m.dim p.dim q.dim).symm Y)
          (finCongr (Nat.mul_assoc m.dim p.dim q.dim).symm Y')]
        rw [choi_kronArrow (f := kronArrow A B) (g := D)]
        rw [choi_kronArrow (f := A) (g := B)]
      exact (C.mul_assoc _ _ _).symm
    refine Subtype.ext (funext fun ρ => funext fun Z => funext fun Z' => ?_)
    rw [action_apply (kronArrow A (kronArrow B D) ≫ assocChan M.dim P.dim Q.dim) ρ Z Z',
      action_apply (assocChan m.dim p.dim q.dim ≫ kronArrow (kronArrow A B) D) ρ Z Z']
    refine sumL_map_congr (fun a _ => sumL_map_congr (fun a' _ => ?_))
    rw [hchoi Z Z' a a']

  /-! ## 9. The unitors' and the braid's naturality, and the braid's split -/

  /-- The identity arrow's Choi form — the unit factors' entry in §9. -/
  theorem choi_id (n : CPM) (b b' a a' : Fin n.dim) :
      choi (chanList (𝟙 n)) (chanOps (𝟙 n)) b b' a a' = matUnit a a' b b' := by
    rw [choi_eq_action]
    rfl

  /-- Every matrix unit of `Fin 1` is the scalar one — so a dimension-one factor
  contributes a factor `C.one` to every Choi product. -/
  theorem matUnit_fin_one (a a' b b' : Fin 1) : matUnit a a' b b' = C.one := by
    rw [show b = a from Subsingleton.elim b a, show b' = a' from Subsingleton.elim b' a']
    simp [matUnit]

  /-- The braid reads its argument through the product enumeration and the swap:
  the two components are exchanged. -/
  theorem braid_symm_split {a b : ℕ} (W : Fin (a * b)) :
      (finProdFinEquiv (m := b) (n := a)).symm (braidEquiv a b W)
        = (((finProdFinEquiv (m := a) (n := b)).symm W).2,
           ((finProdFinEquiv (m := a) (n := b)).symm W).1) := by
    have h : braidEquiv a b W = finProdFinEquiv (m := b) (n := a)
        ((Equiv.prodComm (α := Fin a) (β := Fin b))
          ((finProdFinEquiv (m := a) (n := b)).symm W)) := rfl
    rw [h, Equiv.symm_apply_apply]
    rfl

  /-- The braid's inverse reads its argument the other way round. -/
  theorem braid_symm_split_inv {a b : ℕ} (Z : Fin (b * a)) :
      (finProdFinEquiv (m := a) (n := b)).symm ((braidEquiv a b).symm Z)
        = (((finProdFinEquiv (m := b) (n := a)).symm Z).2,
           ((finProdFinEquiv (m := b) (n := a)).symm Z).1) := by
    have h := braid_symm_split (a := a) (b := b) ((braidEquiv a b).symm Z)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]

  /-- **§4's left-unitor identity**: `A ≫ λ = λ ≫ (1 ⊗ A)`. The dimension-one
  factor contributes `C.one`, and the target index transports by §6's unitor
  lemma. -/
  theorem unitorL_nat {m M : CPM} (A : m ⟶ M) :
      A ≫ unitorL M.dim = unitorL m.dim ≫ kronArrow (𝟙 (⟨1⟩ : CPM)) A := by
    have hesM : (finCongr (Nat.one_mul M.dim).symm).symm = finCongr (Nat.one_mul M.dim) := by
      rw [finCongr_symm]
    have hasM : ∀ (Y Y' : Fin m.dim), (unitorL m.dim).val (matUnit Y Y')
        = matUnit (finCongr (Nat.one_mul m.dim).symm Y)
            (finCongr (Nat.one_mul m.dim).symm Y') := by
      intro Y Y'
      simp only [unitorL, permChan]
      exact matConj_matUnit _ _ _
    have hYZ : ∀ (Z : Fin (1 * M.dim)),
        ((finProdFinEquiv (m := 1) (n := M.dim)).symm Z).2
          = finCongr (Nat.one_mul M.dim) Z := by
      intro Z
      rw [unitorL_symm_eq]
    have hY : ∀ (Y : Fin m.dim),
        ((finProdFinEquiv (m := 1) (n := m.dim)).symm
          (finCongr (Nat.one_mul m.dim).symm Y)).2 = Y := by
      intro Y
      rw [unitorL_symm_eq]
      apply Fin.ext
      rw [finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
    have hchoi : ∀ (Z Z' : Fin (1 * M.dim)) (Y Y' : Fin m.dim),
        choi (chanList (A ≫ unitorL M.dim)) (chanOps (A ≫ unitorL M.dim)) Z Z' Y Y'
        = choi (chanList (unitorL m.dim ≫ kronArrow (𝟙 (⟨1⟩ : CPM)) A))
            (chanOps (unitorL m.dim ≫ kronArrow (𝟙 (⟨1⟩ : CPM)) A)) Z Z' Y Y' := by
      intro Z Z' Y Y'
      conv_lhs =>
        rw [choi_eq_action, channel_comp_apply]
        simp only [unitorL, permChan, matConj]
        rw [hesM]
        rw [← choi_eq_action A (finCongr (Nat.one_mul M.dim) Z)
          (finCongr (Nat.one_mul M.dim) Z') Y Y']
      conv_rhs =>
        rw [choi_eq_action, channel_comp_apply]
        rw [hasM Y Y']
        rw [← choi_eq_action (kronArrow (𝟙 (⟨1⟩ : CPM)) A) Z Z'
          (finCongr (Nat.one_mul m.dim).symm Y) (finCongr (Nat.one_mul m.dim).symm Y')]
        rw [choi_kronArrow (f := 𝟙 (⟨1⟩ : CPM)) (g := A)]
        rw [choi_id]
        rw [matUnit_fin_one, C.one_mul]
        rw [hYZ Z, hYZ Z', hY Y, hY Y']
    refine Subtype.ext (funext fun ρ => funext fun Z => funext fun Z' => ?_)
    rw [action_apply (A ≫ unitorL M.dim) ρ Z Z',
      action_apply (unitorL m.dim ≫ kronArrow (𝟙 (⟨1⟩ : CPM)) A) ρ Z Z']
    refine sumL_map_congr (fun a _ => sumL_map_congr (fun a' _ => ?_))
    rw [hchoi Z Z' a a']

  /-- **§4's right-unitor identity**: `A ≫ ρ = ρ ≫ (A ⊗ 1)` — the `Δ = []`
  boundary the fold's last-former-bare creates. -/
  theorem unitorR_nat {m M : CPM} (A : m ⟶ M) :
      A ≫ unitorR M.dim = unitorR m.dim ≫ kronArrow A (𝟙 (⟨1⟩ : CPM)) := by
    have hesM : (finCongr (Nat.mul_one M.dim).symm).symm = finCongr (Nat.mul_one M.dim) := by
      rw [finCongr_symm]
    have hasM : ∀ (Y Y' : Fin m.dim), (unitorR m.dim).val (matUnit Y Y')
        = matUnit (finCongr (Nat.mul_one m.dim).symm Y)
            (finCongr (Nat.mul_one m.dim).symm Y') := by
      intro Y Y'
      simp only [unitorR, permChan]
      exact matConj_matUnit _ _ _
    have hZW : ∀ (Z : Fin (M.dim * 1)),
        ((finProdFinEquiv (m := M.dim) (n := 1)).symm Z).1
          = finCongr (Nat.mul_one M.dim) Z := by
      intro Z
      rw [unitorR_symm_eq]
    have hY : ∀ (Y : Fin m.dim),
        ((finProdFinEquiv (m := m.dim) (n := 1)).symm
          (finCongr (Nat.mul_one m.dim).symm Y)).1 = Y := by
      intro Y
      rw [unitorR_symm_eq]
      apply Fin.ext
      rw [finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
    have hchoi : ∀ (Z Z' : Fin (M.dim * 1)) (Y Y' : Fin m.dim),
        choi (chanList (A ≫ unitorR M.dim)) (chanOps (A ≫ unitorR M.dim)) Z Z' Y Y'
        = choi (chanList (unitorR m.dim ≫ kronArrow A (𝟙 (⟨1⟩ : CPM))))
            (chanOps (unitorR m.dim ≫ kronArrow A (𝟙 (⟨1⟩ : CPM)))) Z Z' Y Y' := by
      intro Z Z' Y Y'
      conv_lhs =>
        rw [choi_eq_action, channel_comp_apply]
        simp only [unitorR, permChan, matConj]
        rw [hesM]
        rw [← choi_eq_action A (finCongr (Nat.mul_one M.dim) Z)
          (finCongr (Nat.mul_one M.dim) Z') Y Y']
      conv_rhs =>
        rw [choi_eq_action, channel_comp_apply]
        rw [hasM Y Y']
        rw [← choi_eq_action (kronArrow A (𝟙 (⟨1⟩ : CPM))) Z Z'
          (finCongr (Nat.mul_one m.dim).symm Y) (finCongr (Nat.mul_one m.dim).symm Y')]
        rw [choi_kronArrow (f := A) (g := 𝟙 (⟨1⟩ : CPM))]
        rw [choi_id]
        rw [matUnit_fin_one, C.mul_one]
        rw [hZW Z, hZW Z', hY Y, hY Y']
    refine Subtype.ext (funext fun ρ => funext fun Z => funext fun Z' => ?_)
    rw [action_apply (A ≫ unitorR M.dim) ρ Z Z',
      action_apply (unitorR m.dim ≫ kronArrow A (𝟙 (⟨1⟩ : CPM))) ρ Z Z']
    refine sumL_map_congr (fun a _ => sumL_map_congr (fun a' _ => ?_))
    rw [hchoi Z Z' a a']

  /-- **§4's braid identity**: `(A ⊗ B) ≫ β = β ≫ (B ⊗ A)`. No mixed-radix
  lemma is needed here — the braid IS the radix swap (§2's finding), so its split
  is `prodComm` at the pair grain (`braid_symm_split`/`braid_symm_split_inv`) and
  the two sides differ only by `C.mul_comm`. -/
  theorem braid_nat {m M p P : CPM} (A : m ⟶ M) (B : p ⟶ P) :
      kronArrow A B ≫ braidChan M.dim P.dim
        = braidChan m.dim p.dim ≫ kronArrow B A := by
    have hbc : ∀ (Y Y' : Fin (m.dim * p.dim)),
        (braidChan m.dim p.dim).val (matUnit Y Y')
          = matUnit (braidEquiv m.dim p.dim Y) (braidEquiv m.dim p.dim Y') := by
      intro Y Y'
      simp only [braidChan, permChan]
      exact matConj_matUnit _ _ _
    have hchoi : ∀ (Z Z' : Fin (P.dim * M.dim)) (Y Y' : Fin (m.dim * p.dim)),
        choi (chanList (kronArrow A B ≫ braidChan M.dim P.dim))
          (chanOps (kronArrow A B ≫ braidChan M.dim P.dim)) Z Z' Y Y'
        = choi (chanList (braidChan m.dim p.dim ≫ kronArrow B A))
            (chanOps (braidChan m.dim p.dim ≫ kronArrow B A)) Z Z' Y Y' := by
      intro Z Z' Y Y'
      conv_lhs =>
        rw [choi_eq_action, channel_comp_apply]
        simp only [braidChan, permChan, matConj]
        rw [← choi_eq_action (kronArrow A B) ((braidEquiv M.dim P.dim).symm Z)
          ((braidEquiv M.dim P.dim).symm Z') Y Y']
        rw [choi_kronArrow (f := A) (g := B)]
        rw [braid_symm_split_inv (Z := Z), braid_symm_split_inv (Z := Z')]
        simp only [Prod.fst, Prod.snd]
      conv_rhs =>
        rw [choi_eq_action, channel_comp_apply]
        rw [hbc Y Y']
        rw [← choi_eq_action (kronArrow B A) Z Z'
          (braidEquiv m.dim p.dim Y) (braidEquiv m.dim p.dim Y')]
        rw [choi_kronArrow (f := B) (g := A)]
        rw [braid_symm_split (W := Y), braid_symm_split (W := Y')]
        simp only [Prod.fst, Prod.snd]
      exact C.mul_comm _ _
    refine Subtype.ext (funext fun ρ => funext fun Z => funext fun Z' => ?_)
    rw [action_apply (kronArrow A B ≫ braidChan M.dim P.dim) ρ Z Z',
      action_apply (braidChan m.dim p.dim ≫ kronArrow B A) ρ Z Z']
    refine sumL_map_congr (fun a _ => sumL_map_congr (fun a' _ => ?_))
    rw [hchoi Z Z' a a']

  /-! ## 10. The natural transformations §4's identities make natural

  `tensorFunctorMap` is the pointwise tensor read on NATURAL TRANSFORMATIONS
  (`kronArrow` is a bifunctor, so this is its pointwise lift and its naturality
  square is `kronArrow_map_comp`). The four coherences below are natural
  transformations of `[ℕᵒᵖ, CPM]` whose naturality squares ARE §8-§9's
  identities, and `ctxAppendNT` is then built by the SAME recursion as
  `ctxAppend` (§3) — so it is natural BY CONSTRUCTION and no coherence is
  hypothesised. -/

  /-- **The pointwise tensor on natural transformations.** -/
  noncomputable def tensorFunctorMap {F G F' G' : ℕᵒᵖ ⥤ CPM} (φ : F ⟶ F') (ψ : G ⟶ G') :
      tensorFunctor F G ⟶ tensorFunctor F' G' where
    app n := kronArrow (φ.app n) (ψ.app n)
    naturality {X Y} f := by
      show kronArrow (F.map f) (G.map f) ≫ kronArrow (φ.app Y) (ψ.app Y)
        = kronArrow (φ.app X) (ψ.app X) ≫ kronArrow (F'.map f) (G'.map f)
      rw [kronArrow_map_comp, kronArrow_map_comp, φ.naturality f, ψ.naturality f]

  /-- The pointwise tensor on transformations is itself functorial — the two
  laws the rows' composites consume. -/
  theorem tensorFunctorMap_id (F G : ℕᵒᵖ ⥤ CPM) :
      tensorFunctorMap (𝟙 F) (𝟙 G) = 𝟙 (tensorFunctor F G) := by
    refine NatTrans.ext ?_
    funext n
    show kronArrow (𝟙 (F.obj n)) (𝟙 (G.obj n)) = 𝟙 (tensorObj (F.obj n) (G.obj n))
    exact kronArrow_map_id _ _

  /-- **The associator as a natural transformation** — §8's `assoc_nat` is its
  naturality square. -/
  noncomputable def assocNT (F G H : ℕᵒᵖ ⥤ CPM) :
      tensorFunctor F (tensorFunctor G H) ⟶ tensorFunctor (tensorFunctor F G) H where
    app n := assocChan (F.obj n).dim (G.obj n).dim (H.obj n).dim
    naturality {X Y} f := assoc_nat (F.map f) (G.map f) (H.map f)

  /-- **The left unitor as a natural transformation** — §9's `unitorL_nat`. -/
  noncomputable def unitorLNT (F : ℕᵒᵖ ⥤ CPM) : F ⟶ tensorFunctor unitFun F where
    app n := unitorL (F.obj n).dim
    naturality {X Y} f := unitorL_nat (F.map f)

  /-- **The right unitor as a natural transformation** — §9's `unitorR_nat`. -/
  noncomputable def unitorRNT (F : ℕᵒᵖ ⥤ CPM) : F ⟶ tensorFunctor F unitFun where
    app n := unitorR (F.obj n).dim
    naturality {X Y} f := unitorR_nat (F.map f)

  /-- **The braid as a natural transformation** — §9's `braid_nat`. -/
  noncomputable def braidNT (F G : ℕᵒᵖ ⥤ CPM) : tensorFunctor F G ⟶ tensorFunctor G F where
    app n := braidChan (F.obj n).dim (G.obj n).dim
    naturality {X Y} f := braid_nat (F.map f) (G.map f)

  /-! ## 11. `ctxAppendNT` — Wall A's lift, natural by construction

  §3's `ctxAppend` was a family of arrows in `CPM`, one per context pair. The
  SAME recursion at the functor-category grain gives a natural transformation:
  the `cons` case spends §10's associator on the tensor of transformations, the
  empty cases spend the two unitors, and the singleton-against-a-long-context
  case IS the identity. Nothing is hypothesised: naturality is the naturality of
  the pieces, and §8-§9 prove those. -/

  /-- **THE APPEND, AS A NATURAL TRANSFORMATION**:
  `objOfCtx (Γ ++ Δ) ⟶ objOfCtx Γ ⊗ objOfCtx Δ` for every pair of contexts. -/
  noncomputable def ctxAppendNT : (Γ Δ : List Dcare.Ty) →
      (objOfCtx (Γ ++ Δ) ⟶ tensorFunctor (objOfCtx Γ) (objOfCtx Δ))
    | [], Δ => unitorLNT (objOfCtx Δ)
    | [T], [] => unitorRNT (objOf T)
    | [T], U :: rest => 𝟙 (tensorFunctor (objOf T) (objOfCtx (U :: rest)))
    | T :: U :: rest, Δ =>
        tensorFunctorMap (𝟙 (objOf T)) (ctxAppendNT (U :: rest) Δ) ≫
          assocNT (objOf T) (objOfCtx (U :: rest)) (objOfCtx Δ)

  /-- The append at the empty left context is the left unitor. -/
  theorem ctxAppendNT_nil (Δ : List Dcare.Ty) :
      ctxAppendNT [] Δ = unitorLNT (objOfCtx Δ) := rfl

  /-- The append at an empty right context is the right unitor. -/
  theorem ctxAppendNT_singleton_nil (T : Dcare.Ty) :
      ctxAppendNT [T] [] = unitorRNT (objOf T) := rfl

  /-- The append's induction step is the tensor of the rest's append with the
  associator — exactly §3's `ctxAppend_cons_cons`, one grain up. -/
  theorem ctxAppendNT_cons_cons (T U : Dcare.Ty) (rest Δ : List Dcare.Ty) :
      ctxAppendNT (T :: U :: rest) Δ =
        tensorFunctorMap (𝟙 (objOf T)) (ctxAppendNT (U :: rest) Δ) ≫
          assocNT (objOf T) (objOfCtx (U :: rest)) (objOfCtx Δ) := rfl

  /-! ## 12. The rows Wall A unlocks

  `pair` is §3's `denote_pair_act` lifted: the append composed with the tensor of
  the two premises' transformations. `cons`/`snoc` need a MODEL channel each
  (§12's fields, per S2b's finding), so their rows are the append, the tensor of
  the premises, and the model's channel. `lete` needs the braid and the
  associator and, at the boundary `Γ₂ = []`, the DROPPED-UNIT map — §14 builds it
  and states the row. Nothing here is hypothesised. -/

  /-- **THE `pair` ROW**: `Γ ++ Δ` split into `Γ` and `Δ`, then the two
  premises' rows tensored. `objOf (.tensor a b)` IS `objOf a ⊗ objOf b`
  (DenoteObj §13), so the row's codomain is the conclusion's clause. -/
  noncomputable def denote_pair (a b : Dcare.Ty) (Γ Δ : List Dcare.Ty)
      (hl : objOfCtx Γ ⟶ objOf a) (hr : objOfCtx Δ ⟶ objOf b) :
      objOfCtx (Γ ++ Δ) ⟶ objOf (.tensor a b) :=
    ctxAppendNT Γ Δ ≫ tensorFunctorMap hl hr

  /-- **THE `cons` ROW**: the model's stream channel after the append and the two
  premises (`content` and `▷stream`), per Typing.lean:87-90. -/
  noncomputable def denote_cons (M : Model) (Γ Δ : List Dcare.Ty)
      (hc : objOfCtx Γ ⟶ objOf .content) (ht : objOfCtx Δ ⟶ objOf (.later .stream)) :
      objOfCtx (Γ ++ Δ) ⟶ objOf .stream :=
    ctxAppendNT Γ Δ ≫ tensorFunctorMap hc ht ≫ M.consChan

  /-- **THE `snoc` ROW**: the model's trace-append channel after the append and
  the two premises (`trace` and `content`), per Typing.lean:92-95. -/
  noncomputable def denote_snoc (M : Model) (Γ Δ : List Dcare.Ty)
      (ht : objOfCtx Γ ⟶ objOf .trace) (hu : objOfCtx Δ ⟶ objOf .content) :
      objOfCtx (Γ ++ Δ) ⟶ objOf .trace :=
    ctxAppendNT Γ Δ ≫ tensorFunctorMap ht hu ≫ M.snocChan

  /-! ## 13. What was still missing, named — and what §15 closed

  NOTE (S5): both bullets below were S2c's status. §15 CLOSES them, and the
  record is kept because the shape of each gap is the finding.

  * `contr` — needs a COPY channel `k ⟶ k ⊗ k` at an arbitrary dimension. The
    lane has it only at `Bool` (`copy_tp`, `copy_not_unital`), so it is a `Model`
    field (`contrChan`) at the `Option`-preserving grain of its non-linearity
    gate (`k.isLinear = false`), and the row also needs the INVERSE associator
    (to reach `A ⊗ (A ⊗ Γ)` from `(A ⊗ A) ⊗ Γ`). Stated here, not faked.
  * `weak` — `k :: Γ` from `Γ`: the row drops the head factor,
    `objOf k ⊗ objOfCtx Γ ⟶ objOfCtx Γ`. That is NOT the inverse unitor (which
    would be `(objOf k ⊗ 1) ⟶ objOf k`) but a DISCARD — a partial trace on the
    head factor, hence a model-shaped choice the lane states only at `Bool`
    (`Cpm.trace_out_tp`). `weak` therefore needs a `Model` field of its own, not
    just one more coherence.

  THE PIECE NEITHER BULLET NAMED: a cell-grain copy is not a natural
  transformation at an arbitrary factor, so `contr` is statable only because the
  gate makes the head's clause CONSTANT (`objOf_eq_constFun_of_not_linear`,
  §15). `weak`'s discard needs no such thing — a partial trace is level-natural
  at every factor — which is why its row carries no gate. -/
  /-! ## 14. The dropped unit, and the `lete` row

  `lete`'s body context is `b :: a :: Γ₂`, and when `Γ₂ = []` the composite lands
  on `B ⊗ A` while the append gives `(A ⊗ B) ⊗ 1`: the map that DROPS a trailing
  unit is the inverse of §10's `unitorRNT`, and this section builds it with its
  naturality (the same Choi computation as §9's `unitorR_nat`, with the cast
  reversed). With it, `lete` needs no model channel (S2b's finding): the braid,
  the associator and the unitor's inverse carry it. -/

  /-- **The dropped unit**: `a ⊗ 1 ⟶ a`, the inverse of `unitorR a`. -/
  noncomputable def unitorRInv (a : ℕ) : (⟨a * 1⟩ : CPM) ⟶ ⟨a⟩ :=
    permChan (finCongr (Nat.mul_one a))

  /-- **The dropped unit's naturality**: `(A ⊗ 1) ≫ (dropped 1) = (dropped 1) ≫ A`. -/
  theorem unitorRInv_nat {m M : CPM} (A : m ⟶ M) :
      kronArrow A (𝟙 (⟨1⟩ : CPM)) ≫ unitorRInv M.dim = unitorRInv m.dim ≫ A := by
    have hesM : (finCongr (Nat.mul_one M.dim)).symm = finCongr (Nat.mul_one M.dim).symm := rfl
    have hasM : ∀ (Y Y' : Fin (m.dim * 1)), (unitorRInv m.dim).val (matUnit Y Y')
        = matUnit (finCongr (Nat.mul_one m.dim) Y) (finCongr (Nat.mul_one m.dim) Y') := by
      intro Y Y'
      simp only [unitorRInv, permChan]
      exact matConj_matUnit _ _ _
    have hZW : ∀ (Z : Fin M.dim),
        ((finProdFinEquiv (m := M.dim) (n := 1)).symm
          (finCongr (Nat.mul_one M.dim).symm Z)).1 = Z := by
      intro Z
      rw [unitorR_symm_eq]
      apply Fin.ext
      rw [finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
    have hY : ∀ (Y : Fin (m.dim * 1)),
        ((finProdFinEquiv (m := m.dim) (n := 1)).symm Y).1
          = finCongr (Nat.mul_one m.dim) Y := by
      intro Y
      rw [unitorR_symm_eq]
    have hchoi : ∀ (Z Z' : Fin M.dim) (Y Y' : Fin (m.dim * 1)),
        choi (chanList (kronArrow A (𝟙 (⟨1⟩ : CPM)) ≫ unitorRInv M.dim))
            (chanOps (kronArrow A (𝟙 (⟨1⟩ : CPM)) ≫ unitorRInv M.dim)) Z Z' Y Y'
        = choi (chanList (unitorRInv m.dim ≫ A))
            (chanOps (unitorRInv m.dim ≫ A)) Z Z' Y Y' := by
      intro Z Z' Y Y'
      conv_lhs =>
        rw [choi_eq_action, channel_comp_apply]
        simp only [unitorRInv, permChan, matConj]
        rw [hesM]
        rw [← choi_eq_action (kronArrow A (𝟙 (⟨1⟩ : CPM)))
          (finCongr (Nat.mul_one M.dim).symm Z)
          (finCongr (Nat.mul_one M.dim).symm Z') Y Y']
        rw [choi_kronArrow (f := A) (g := 𝟙 (⟨1⟩ : CPM))]
        rw [choi_id, matUnit_fin_one, C.mul_one]
        rw [hZW Z, hZW Z', hY Y, hY Y']
      conv_rhs =>
        rw [choi_eq_action, channel_comp_apply]
        rw [hasM Y Y']
        rw [← choi_eq_action A Z Z' (finCongr (Nat.mul_one m.dim) Y)
          (finCongr (Nat.mul_one m.dim) Y')]
    refine Subtype.ext (funext fun ρ => funext fun Z => funext fun Z' => ?_)
    rw [action_apply (kronArrow A (𝟙 (⟨1⟩ : CPM)) ≫ unitorRInv M.dim) ρ Z Z',
      action_apply (unitorRInv m.dim ≫ A) ρ Z Z']
    refine sumL_map_congr (fun a _ => sumL_map_congr (fun a' _ => ?_))
    rw [hchoi Z Z' a a']

  /-- **The dropped unit as a natural transformation**. -/
  noncomputable def unitorRInvNT (F : ℕᵒᵖ ⥤ CPM) : tensorFunctor F unitFun ⟶ F where
    app n := unitorRInv (F.obj n).dim
    naturality {X Y} f := unitorRInv_nat (F.map f)

  /-- **The `lete` coherence**: `(A ⊗ B) ⊗ C ⟶ objOfCtx (b :: a :: C)`, i.e.
  `(A ⊗ B) ⊗ C ⟶ B ⊗ (A ⊗ C)` for a non-empty `C` (braid `A ⊗ B` to `B ⊗ A`,
  then the associator) and `(A ⊗ B) ⊗ 1 ⟶ B ⊗ A` when `C = []` (drop the unit,
  then braid). -/
  noncomputable def leteCoherence (a b : Dcare.Ty) : (Γ₂ : List Dcare.Ty) →
      (tensorFunctor (tensorFunctor (objOf a) (objOf b)) (objOfCtx Γ₂) ⟶
        objOfCtx (b :: a :: Γ₂))
    | [] => unitorRInvNT (tensorFunctor (objOf a) (objOf b)) ≫ braidNT (objOf a) (objOf b)
    | C :: rest =>
        braidNT (tensorFunctor (objOf a) (objOf b)) (objOfCtx (C :: rest)) ≫
          assocNT (objOfCtx (C :: rest)) (objOf a) (objOf b) ≫
          braidNT (tensorFunctor (objOfCtx (C :: rest)) (objOf a)) (objOf b) ≫
          tensorFunctorMap (𝟙 (objOf b)) (braidNT (objOfCtx (C :: rest)) (objOf a))

  /-- **THE `lete` ROW** (§12 of the brief, no model channel): the append, the
  tensor of `t`'s row with the context, the `lete` coherence, and the body's row.
  The typing's `hs : Γ₁ ++ Γ₂ = E` is read once — the row is stated at the
  append's own context, exactly as `denote_pair_act` (§3) records for `pair`. -/
  noncomputable def denote_lete (a b c : Dcare.Ty) (Γ₁ Γ₂ : List Dcare.Ty)
      (ht : objOfCtx Γ₁ ⟶ objOf (.tensor a b))
      (hb : objOfCtx (b :: a :: Γ₂) ⟶ objOf c) :
      objOfCtx (Γ₁ ++ Γ₂) ⟶ objOf c :=
    ctxAppendNT Γ₁ Γ₂ ≫ tensorFunctorMap ht (𝟙 (objOfCtx Γ₂)) ≫
      leteCoherence a b Γ₂ ≫ hb

  /-! ## 15. The structural rows: `contr` and `weak`

  §13 named two gaps. Both are CLOSED here, and what closes them is a fact about
  the OBJECT TABLE, not a new coherence:

  * `contr` needs the inverse associator (§2's `assocInv`, whose naturality is
    below) to reach `A ⊗ (A ⊗ Γ)` from `(A ⊗ A) ⊗ Γ`, plus a copy channel at an
    arbitrary dimension — `Model.contrChan`, a cell-grain model field.
  * `weak` needs a DISCARD channel on the head factor — `Model.weakChan`, a
    model field over factors.

  WHY THE COPY IS STATABLE AT ALL (the piece §13 did not have). A row is a
  natural transformation, so a cell-grain copy has to be lifted to one, and that
  lift needs the head's clause to be a CONSTANT functor. dcare's gate is exactly
  what supplies it: `contr` fires only on `k.isLinear = false`
  (dcare/lean/Dcare/Typing.lean:98-100), and `objOf_eq_constFun_of_not_linear`
  proves that every such `k` denotes `constFun (dimOf k)`. So the gate is not
  bookkeeping — it is the hypothesis that makes contraction a row. `weak`'s
  discard needs no gate: a partial trace is level-natural at EVERY factor, so
  `denote_weak` holds for every `k` (strictly stronger than the rule).

  NATURALITY OF THE TWO MODEL CHANNELS IS NOT REQUIRED, and is not claimed: they
  are model parameters, like `genChan`/`redChan`/`objChan`/`consChan`/`snocChan`
  in `Companion/Denote.lean` §1. `contrChan` is a CELL (one channel per
  dimension, no square between dimensions is asked for, and the lift below is a
  natural transformation only because the head clause is constant);
  `weakChan` quantifies over factors with no square between DIFFERENT factors
  (its level-naturality is part of the arrow type every row has). What is proved
  here is what a row must prove: that the composite is an arrow of
  `[ℕᵒᵖ, CPM]` at the table's grain. -/

  /-- **The inverse associator's naturality** — the mirror of §8's `assoc_nat`.
  PROVED, not assumed: it is `assoc_nat` conjugated by the two inverse laws of
  §2, i.e. the general fact that the inverse of a natural isomorphism between
  fixed objects is natural. No coherence and no `Model` field is spent. -/
  theorem assocInv_nat {m M p P q Q : CPM} (A : m ⟶ M) (B : p ⟶ P) (D : q ⟶ Q) :
      kronArrow (kronArrow A B) D ≫ assocInv M.dim P.dim Q.dim
        = assocInv m.dim p.dim q.dim ≫ kronArrow A (kronArrow B D) := by
    have h := assoc_nat A B D
    have hstep : assocInv m.dim p.dim q.dim ≫ kronArrow A (kronArrow B D) ≫
        assocChan M.dim P.dim Q.dim = kronArrow (kronArrow A B) D := by
      rw [h, ← Category.assoc, assocInv_assocChan, Category.id_comp]
    calc kronArrow (kronArrow A B) D ≫ assocInv M.dim P.dim Q.dim
        = (assocInv m.dim p.dim q.dim ≫ kronArrow A (kronArrow B D) ≫
            assocChan M.dim P.dim Q.dim) ≫ assocInv M.dim P.dim Q.dim := by rw [hstep]
      _ = assocInv m.dim p.dim q.dim ≫ kronArrow A (kronArrow B D) := by
          simp only [Category.assoc, assocChan_assocInv, Category.comp_id]

  /-- **The inverse associator as a natural transformation** — §15's
  `assocInv_nat` is its naturality square, exactly as `assocNT` is `assoc_nat`'s.
  This is the map the `contr` row spends to put a split context's two parts back
  inside the fold. -/
  noncomputable def assocInvNT (F G H : ℕᵒᵖ ⥤ CPM) :
      tensorFunctor (tensorFunctor F G) H ⟶ tensorFunctor F (tensorFunctor G H) where
    app n := assocInv (F.obj n).dim (G.obj n).dim (H.obj n).dim
    naturality {X Y} f := assocInv_nat (F.map f) (G.map f) (H.map f)

  /-- **The tensor of two constant clauses is constant** — the one functor
  equality the copy's lift needs, proved by `Functor.hext`: both sides have the
  same objects at every level and `kronArrow` of two identity actions IS the
  identity action (`kronArrow_map_id`). -/
  theorem tensorFunctor_constFun (a b : ℕ) :
      tensorFunctor (constFun a) (constFun b) = constFun (a * b) := by
    refine Functor.hext (fun _ => rfl) (fun _ _ _ => ?_)
    exact heq_of_eq (kronArrow_map_id (⟨a⟩ : CPM) (⟨b⟩ : CPM))

  /-- **THE NON-LINEARITY GATE IS WHAT MAKES THE COPY A ROW**: every type dcare's
  `contr` rule may contract denotes a CONSTANT clause. Proved by induction on the
  former; the three linear formers are the gate's own absurd cases
  (`content`/`stream`/`trace` are linear, so `hk` is `true = false`), and the
  composite formers split the gate (`Bool.or_eq_false_iff`). This is a statement
  about the OBJECT TABLE (`DenoteObj` §13-§14), and it is the only place the gate
  is consumed. -/
  theorem objOf_eq_constFun_of_not_linear : (k : Dcare.Ty) → k.isLinear = false →
      objOf k = constFun (dimOf k)
    | .content, hk => by simp [Dcare.Ty.isLinear] at hk
    | .knower, _ => rfl
    | .knowledge, _ => rfl
    | .value, _ => rfl
    | .stream, hk => by simp [Dcare.Ty.isLinear] at hk
    | .trace, hk => by simp [Dcare.Ty.isLinear] at hk
    | .later T, hk => by
        have ih := objOf_eq_constFun_of_not_linear T hk
        show shiftAsFunctor (objOf T) = constFun (dimOf (.later T))
        rw [dimOf_later, ih]
        rfl
    | .tensor A B, hk => by
        have hA : A.isLinear = false := (Bool.or_eq_false_iff.mp hk).1
        have hB : B.isLinear = false := (Bool.or_eq_false_iff.mp hk).2
        show tensorFunctor (objOf A) (objOf B) = constFun (dimOf (.tensor A B))
        rw [dimOf_tensor, objOf_eq_constFun_of_not_linear A hA,
          objOf_eq_constFun_of_not_linear B hB]
        exact tensorFunctor_constFun (dimOf A) (dimOf B)
    | .arrow _ _, _ => rfl
    | .unit, _ => rfl

  /-- **The copy at `objOf k`'s clause**, for a contractible `k`: the model's
  constant-clause copy carried along `objOf_eq_constFun_of_not_linear`. This is
  the ONLY place the gate enters the row, and the cast is why the field can be
  stated between constant clauses instead of at an arbitrary one. -/
  noncomputable def copyNT (M : Model) (k : Dcare.Ty) (hk : k.isLinear = false) :
      objOf k ⟶ tensorFunctor (objOf k) (objOf k) :=
    (objOf_eq_constFun_of_not_linear k hk) ▸ M.contrChan (dimOf k)

  /-- **THE `contr` COHERENCE**: `objOfCtx (k :: Γ) ⟶ objOfCtx (k :: k :: Γ)`,
  the small context INTO the big one. For `Γ = []` it is the copy itself; for a
  longer context it copies the head under the rest of the fold
  (`tensorFunctorMap copy 𝟙`), which lands on `(A ⊗ A) ⊗ Γ`, and §2's
  `assocInvNT` re-nests it to `A ⊗ (A ⊗ Γ)` — §13's named gap, closed. -/
  noncomputable def contrCoherence (M : Model) (k : Dcare.Ty) (hk : k.isLinear = false) :
      (Γ : List Dcare.Ty) → (objOfCtx (k :: Γ) ⟶ objOfCtx (k :: k :: Γ))
    | [] => copyNT M k hk
    | U :: rest =>
        tensorFunctorMap (copyNT M k hk) (𝟙 (objOfCtx (U :: rest))) ≫
          assocInvNT (objOf k) (objOf k) (objOfCtx (U :: rest))

  /-- **THE `contr` ROW** (dcare/lean/Dcare/Typing.lean:98-100): the premise's
  row is at `k :: k :: Γ` and the conclusion's at `k :: Γ`, so the row is the
  coherence into the big context and then the premise's own channel. The term
  moves with the rule (`t` against `mergeAt 0 t`, Typing.lean:99) and that is
  invisible here for the table's reason: a row is a channel between the
  CONTEXTS' clauses, and the term is the derivation's index, not the arrow's. -/
  noncomputable def denote_contr (M : Model) (k : Dcare.Ty) (Γ : List Dcare.Ty)
      {τ : Dcare.Ty} (hk : k.isLinear = false)
      (h : objOfCtx (k :: k :: Γ) ⟶ objOf τ) :
      objOfCtx (k :: Γ) ⟶ objOf τ :=
    contrCoherence M k hk Γ ≫ h

  /-- **THE `weak` COHERENCE**: `objOfCtx (k :: Γ) ⟶ objOfCtx Γ`, the discard of
  the head factor. A longer context discards `objOf k` under the model's channel;
  the boundary `Γ = []` lands on the unit presheaf, and there the discard is
  reached through §10's right unitor (`objOf k ⟶ objOf k ⊗ 1`) because
  `objOfCtx []` is `unitFun`, not `tensorFunctor (objOf k) unitFun`. -/
  noncomputable def weakCoherence (M : Model) (k : Dcare.Ty) :
      (Γ : List Dcare.Ty) → (objOfCtx (k :: Γ) ⟶ objOfCtx Γ)
    | [] => unitorRNT (objOf k) ≫ M.weakChan (objOf k) unitFun
    | U :: rest => M.weakChan (objOf k) (objOfCtx (U :: rest))

  /-- **THE `weak` ROW** (Typing.lean:107-108): drop the head factor, then the
  premise's channel. dcare's rule carries `hk : k.isLinear = false` and the row
  does NOT consume it — a discard is a partial trace, level-natural at every
  factor, so this row holds for every `k`. That is a strictly stronger statement
  than the rule, and it is stated rather than hidden: the gate is a constraint on
  which TERMS are typed, not on which contexts may be discarded. -/
  noncomputable def denote_weak (M : Model) (k : Dcare.Ty) (Γ : List Dcare.Ty)
      {τ : Dcare.Ty} (h : objOfCtx Γ ⟶ objOf τ) :
      objOfCtx (k :: Γ) ⟶ objOf τ :=
    weakCoherence M k Γ ≫ h

end Companion
