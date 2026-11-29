/-
  Companion/DenoteCtx.lean — S2b of the QGDT denotation campaign: WALL A, the
  CONTEXT side's coherence.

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

  WHAT THIS FILE DOES NOT SHIP, AND EXACTLY WHY (§4). `ctxAppend` is a family of
  arrows in `CPM`, not an arrow of `[ℕᵒᵖ, CPM]`. The lift to a natural
  transformation is ONE identity per coherence — the Kronecker-triple naturality
  — and it is not proved here; §4 states it, names the two lemmas it needs, and
  records what would be false if it were assumed. No claim of this file depends
  on it, and no `Model` field, axiom or hypothesis papers over it.
-/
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

  /-! ## 4. What is NOT here: the lift to `[ℕᵒᵖ, CPM]`, stated precisely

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

end Companion
