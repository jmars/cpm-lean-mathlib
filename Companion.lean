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
is still missing is `objOf` itself: its `trace` clause needs the suffix-discard
restriction to be a channel, which is a unit of its own (DenoteObj.lean's header).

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
import Companion.Ind

namespace Companion

end Companion
