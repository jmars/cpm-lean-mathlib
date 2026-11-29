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
import Companion.Ind

namespace Companion

end Companion
