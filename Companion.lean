/-
The mathlib companion lane of cpm-lean — the root module.

Two payoffs (cpm-lean-mathlib/README.md): the two-way Choi–PSD ⟺ Kraus over ℂ,
and the Ind-completion of CPM with U3's growing chain as a functor `ℕ ⥤ CPM`
and its union `Ind.lim ℕ growFun` as an object of `Ind CPM`.

`Companion/PresheafCat.lean` (S0 of the QGDT denotation campaign) is the third
piece: the public lane's hand-rolled presheaves on ω, read as mathlib functors
`ℕᵒᵖ ⥤ CPM`, with `▷` as precomposition with the successor.
`Companion/DenoteObj.lean` (S1a/S1b/S1c of the same campaign) is the object table
of the care calculus's ten type formers at the dimension grain, plus every clause
that needs no bifunctor: the constants, `▷`, the constant tower, the Choi carrier
as an object, the tensor's TP law, and the trace's coproduct level family. S1b
adds the enumeration lemma `kronElems_finRange_map_finProdFinEquiv` and
`kronArrow`, the pointwise tensor's ARROW as a channel. S1c closes the obstruction
S1b named: the Choi form of a channel action (`choi`, `choi_eq_action`) makes the
Kronecker action PRESENTATION-INDEPENDENT, and the tensor is then a BIFUNCTOR —
`tensorBifunctor : CPM × CPM ⥤ CPM` and its pointwise lift `tensorFunctor`. What
`Companion/DenoteObj.lean` §12-§14 (S2) closes that gap: `trace` denotes at the
constant tower grain (ledger #1417 — the growing family's suffix-discard is not a
channel), so `objOf` is TOTAL, the whole table is level-uniform, and `objOfCtx` is
the context's iterated tensor. `Companion/Denote.lean` (S2's term side) is the term
table: the model's parameters (plan R3), the rows it proves, and the two walls the
remaining rows need, named. `Companion/DenoteCtx.lean` (S2b) is WALL A's
cell-level content: the reindexing channel `permChan` (the primitive every
monoidal coherence of the pointwise tensor is an instance of), the associator,
braid and unitors as TP channels, the context's dimension `ctxDim`, and the
append `ctxAppend` for every pair of contexts — plus §4's precise statement of
the Kronecker-triple naturality that lifts it to a natural transformation and is
NOT proved there. One finding of that unit matters to any later one: the tensor's
symmetry is the PRODUCT-GRAIN swap, not the value-preserving cast along
`Nat.mul_comm` (measured: the cast fixes `4` in `Fin 6`, the swap sends it to
`3`), while the associator and the unitors agree with their value casts at the
spot-checked instances — a value-cast braid would be a channel that typechecks
and is not the coherence.

`Companion/DenoteLamFix.lean` (S2d) is WALL B: `lam`'s two-way route through the
companion's `choi_psd_iff_kraus_ℂ` (a channel's Choi point is a state over ℂ —
PSD and `ptrace1 = 1` are that theorem's `mp`, cited at the `Fin` grain, and the
lane's own `choi` is its entrywise conjugate, not the same matrix), the point's
DETERMINATION of the arrow (`choi_determines`), and `lam`'s row itself: the
normalized Choi point is a CPM arrow because the presentation spreads the body's
Kraus list `dim A` times at scale `1/dim A` (so `dim A · (1/dim A)² = 1/dim A`,
a rational normalization, no square root). `fix` is stated under the DELAY
(`Cpm/Fixpoint.lean:284`, not `shiftP`'s successor precomposition): the orbit is
composition in CPM, its uniqueness is `Cpm.guard_fixpoint_unique`'s induction at
the arrow grain, the lane's own `dephase_fixpoint_*` are cited, and the row
itself is model data with the fixed-point law as a field — because a natural
transformation between CONSTANT presheaves has all its components equal
(`constFun_component_rigid`), so the delay's ticks cannot be the level indexes.

`Companion/DenoteLaws.lean` (S3) is the four LAWS, at the grains the table actually
reaches. (ii) `next` is `▷` with `▷` proved FUNCTORIAL (`tickFunctor`), so the tick
is compositional and the tick spine `tickRow` denotes to exactly `n` shifts where
dcare counts `laterDepth = n` (`tickRow_depth`). (iii) the guarded law is stated in
the plan's own form with `▷` written as `shiftNat` (`denote_fix_guarded_law`) — and
it is an honest collapse: on the constant carriers the table uses, `▷` IS the
identity (`shiftAsFunctor_constFun`, `shiftNat_constPoint`), so the guarded law and
S2d's fixed-point law are the same equation, while the productive guarded equation
lives on the tower where the lane owns it. (iv) the serialization corollary: the
chain's own count (dcare) and the denotation's tick count (the table) are the SAME
`n`, and the lane's `serialization_semantic` is what makes one tick one channel
(`serialization_corollary`), with the fence named — the chain's term is `app`-headed,
so the corollary is stated at its guard spine and not over the chain's term. (i) the
substitution lemma lands at the HEAD binder (the λ-binder's position, dcare's
`linear_cut` at `ΓL = []`): `substSplit`/`substHead` with the identity and
compositionality laws (`substSplit_identity`, `substSplit_identity_single`,
`substSplit_comp`) and the binder re-association's two-sided inverse (`bindSplit`),
after measuring that dcare REFUTES the term-level bridge (`Bridge.lean` §4) and that
the general position needs the inverse associator — the same gap `DenoteCtx` §13
names for `contr`.

`Companion/DenoteLaws.lean` §5-§6 (S6) finish law (i) and settle S2c's flagged
choice. §5 is the GENERAL-POSITION substitution: `substCtx`/`substGen` re-associate
the substituted context against the body's by the split/unsplit recursion (one head
at a time, `bindSplitInv`'s two-sided inverse carrying the `ΓR = []` boundary), and
the identity law holds at EVERY position in one statement (`substGen_identity`) —
strictly stronger than §4's two-case pair — with `substGen_nil` proving the general
operator EXTENDS §4's `substHead`. §6 is the `lete` coherence: the typing
(`Dcare/Typing.lean:63-66`) asks for the PERMUTATION `(A⊗B)⊗Γ₂ ⟶ B⊗(A⊗Γ₂)` and not
for a route, so the inverse-associator route (`leteInvAssocRoute`) and the landed
`leteCoherence` are both admissible witnesses; both are PROVED isomorphisms
(`leteCoherence_inv`, `leteInvAssocRoute_inv`), the two routes are PROVED equal at
the empty tail (`leteCoherence_eq_invAssocRoute_nil`, via the unitor's naturality
at the braid), and above it their equality is the symmetric-monoidal hexagon, which
the tree does not have — stated as the named residual rather than assumed.

`Companion/DenoteCone.lean` (S7) is the tick at the ENDOFUNCTOR level and the
cone the plan's §2 S4 asks for. The direction is settled with evidence: the tick
is `tickOf X : ▷X ⟶ X`, built from `X`'s own one-tick index action (`tickOf`), and
it is NATURAL IN THE CARRIER (`tickOf_natural`: `tickOf` is a natural
transformation `tickFunctor ⟶ 𝟭`), so the delay's equation is stable under `▷`
(`delay_law_shift`) — while the opposite direction (`X ⟶ ▷X`) is data nothing in
`X` selects, and on a constant carrier both collapse to the identity
(`tickOf_constFun`). The lane's tick is that component (`towerP_res_tick`,
`levChan_towerP_tick`: the level arrow's Kraus list IS `dephaseChain.step`). The
cone is a tick algebra with its delay equation (`TickAlgebra`, `IsDelaySolution`),
and `fix` exists as `fixOf` — a function of a UNIQUENESS PROOF, because the
theorems say there is nothing else for it to be a function of: with the canonical
tick EVERY point solves the equation (`delaySolution_of_point`), so uniqueness
holds exactly when the carrier has at most one point (`delaySolution_unique_iff`),
and that fails at `constFun 2`, which has two distinct points (`prepPoint_ne`),
hence two distinct solutions (`delay_not_unique`) and no `fix`
(`no_fix_of_constTwo`). S4's falsifier (a) is therefore a THEOREM, not an
example. The landed rows are recovered rather than re-proved: a `FixRow` IS a
constant tick algebra (`fixRowAlgebra`) and its law IS the cone's equation
(`fixRow_iff_delaySolution`), so S3's `denote_fix_guarded_law` is the cone's law
at the constant grain (`cone_recovers_guarded_law`).

`Companion/DenoteTerms.lean` (S8) is the near side of the table: an ELABORATOR.
`denote? M` walks dcare's own `Dcare.Typed` derivation — the calculus's judgment,
not a mirror type — and returns the composite of the table's rows as an
`Option (objOfCtx Γ ⟶ objOf A)`, `none` exactly where the table has no row at the
derivation's grain. The gap S2/S5/S6/S7 each recorded (no dcare `Typed` term was
ever elaborated against the rows; the rows' types were checked against
`Typing.lean` by hand) is closed by a machine whose `none`s are THEOREMS: `app`
(fenced at `eval_not_tp`), `next` and `lam` at a non-empty context (the
confinement `Denote.lean` §3 measures), and `fix` (its row needs a `FixRow` the
`Model` does not carry). The census is a theorem per constructor — `var`, `unit`,
`nil`, `gen`/`red`/`obj`/`terminate` through the Choi POINT (`arrowRowOf`),
`pair`, `lete`, `cons`, `snoc`, `contr`, `weak`, the `next`/`lam` rows at `[]` —
and the payoff is the campaign's first end-to-end computation: `pair (var 0)
(var 0)` at `[content, content]` denotes the IDENTITY on the 4-dimensional tensor
cell, `cons`/`snoc`/`weak`/`contr` instances denote the model's channels, and
`next^n unit` denotes S3's `tickRow` by running the elaborator instead of by hand.
The `lete` instance's value is the row chain, and its closed form (the braid) is
the TRIANGLE coherence, named and not assumed.

The imports below are the closure U3/U4 build on: they are here at U1 so that
this lane's first `lake build` is the one-time from-source closure build
(MEASURED 788 s / 3049 targets on 32 cores, 3.4 GB) rather than a surprise in a
later unit. Everything the companion declares lives in `namespace Companion`.
-/
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.CategoryTheory.Limits.Indization.Category
import Companion.Complex
import Companion.ChoiComplex
import Companion.CPMCat
import Companion.PresheafCat
import Companion.DenoteObj
import Companion.Denote
import Companion.DenoteCtx
import Companion.DenoteLamFix
import Companion.DenoteLaws
import Companion.DenoteCone
import Companion.DenoteTerms
import Companion.Ind

namespace Companion

end Companion
