# cpm-lean-mathlib — the mathlib companion lane of cpm-lean

A **sibling** lane of `cpm-lean/`, not a subdirectory of it: `cpm-lean/scripts/cpm-check.sh`
rule 6 hashes every file under `cpm-lean/`, so a companion file there would force a public
manifest regeneration and a public gate re-run on every companion edit.

The companion **reads** the public lane (`Cpm` is a path require on `../cpm-lean`) and the fence
runs one way only: rule 7 of this lane's gate fails if any file under `cpm-lean/` imports
`Companion` or `Mathlib`, if the public lakefile gains a require, or if the public tree differs
from `cpm-lean/scripts/cpm-lean.manifest` by a single byte.

```mermaid
flowchart LR
  subgraph pub["cpm-lean — public lane"]
    C["Cpm/<br/>pure core, zero requires"]
  end
  subgraph this["cpm-lean-mathlib — this lane"]
    K["Companion/<br/>the two payoffs"]
  end
  subgraph up["upstream — fetched, never git"]
    M["mathlib4 @ v4.35.0<br/>+ 8 deps<br/>(codeload tarballs)"]
  end
  subgraph cal["dcare — the care calculus"]
    D["Dcare/"]
  end
  C -- "path require ../cpm-lean" --> K
  M -- "path require .lake/packages/*" --> K
  D -- "path require ../dcare/lean" --> K
  K -. "the fence: nothing here may leak back" .-> C
```

## The two payoffs

1. **Choi–PSD ⟺ Kraus over ℂ** (P1). The public lane proves the Kraus/Choi layer over ℚ(i), where
   the Choi matrix of a CP map is not always a sum of two rational squares. Over ℂ it is: the
   companion carries a scalar bridge `Cpm.C → ℂ` and proves both directions. The ℚ(i) obstruction
   stays where it is measured — the public lane's Python probe — and the companion exhibits only
   the ℂ side (`J3_psd_ℂ`).
2. **The Ind-completion** (P2). The public lane's growing chain `growRes` becomes a functor
   `growFun : ℕ ⥤ CPM` whose arrows ARE that chain (no re-proof: `map_id` is
   `growRes_self_action`, `map_comp` is `growRes_action`), and its union is an object
   `growInd : Ind CPM` with the universal property.

## The route (MEASURED in this container, 2026-11-28)

`lake`'s own git is **refused** here (`lake update` on a git require → `external command 'git'
exited with code 1`) and mathlib's olean cache is **dead** (the Cache tool needs git to hash, so
`lake exe cache get` → `failed to fetch cache`). So:

* mathlib and its eight dependencies arrive as **codeload tarballs** at pinned commits
  (`scripts/companion-fetch.sh`, ~39 MB, ~7 s), extracted into `.lake/packages/<name>/`;
* they are declared as **path requires** in `lakefile.toml` — which also overrides mathlib's own
  git requires, so `lake update` resolves with zero git and writes an all-path
  `lake-manifest.json` (committed, 11 entries, no `"type": "git"`) — the eleventh
  being `Dcare` (`../dcare/lean`), the care calculus's own syntax, which
  `Companion/DenoteObj.lean` imports so that the object table is indexed by
  `Dcare.Ty` rather than by a mirrored copy of the ten formers;
* the import closure is **built from source once**: 3049 targets, 788 s on 32 cores, 3.4 GB.
  Afterwards every compile is seconds. `.lake/` is gitignored and never committed.

`lake update` exits **1 at mathlib's post-update hook** (`lake exe cache get`) even when it
succeeded. The fetch script therefore treats the *manifest* as the verdict, not the exit code.

The relative-path require into `.lake/packages/` was the plan's one unmeasured projection; it is
MEASURED to work here (`lake update` → `11 path requires resolved, 0 git`). The documented
fallback (extract under `upstream/<name>/` instead) was therefore not needed and is not in the
tree.

## Using it

The lane is a **sibling** checkout, not a subdirectory: three repositories side by side, because
`lakefile.toml` declares all of its requires as relative paths.

```mermaid
flowchart LR
  R["a directory you own"]
  R --> A["cpm-lean/"]
  R --> B["cpm-lean-mathlib/<br/>(this repo)"]
  R --> C["dcare/"]
```

```sh
mkdir cpm && cd cpm
git clone https://github.com/jmars/cpm-lean.git
git clone https://github.com/jmars/cpm-lean-mathlib.git
git clone https://github.com/jmars/dcare.git dcare

cd cpm-lean-mathlib
bash scripts/companion-fetch.sh    # once: tarballs at their pins, ~10 s; no git, no cache
bash scripts/companion-check.sh    # the gate: ALL 8 RULES PASS
```

The toolchain is pinned by `lean-toolchain` (`leanprover/lean4:v4.35.0`, the same pin as both
siblings); [elan](https://github.com/leanprover/elan) fetches it on first use. The pins the fetch
honours — and that the gate re-verifies byte-for-byte on every run — are listed in
[`scripts/companion-pins.txt`](scripts/companion-pins.txt).

The gate is **offline** (rule 3 forces the network to a dead proxy) and **fails closed** with
`run scripts/companion-fetch.sh (≈13 min once on 32 cores)` when the upstream is absent. The fetch
is a separate step so that a reviewer's gate run does not depend on codeload being up. The first
build of the upstream import closure is the expensive step (3049 targets, 788 s on 32 cores,
3.4 GB); afterwards every compile is seconds.

## The conventions the gate enforces

* **Nothing at root level.** Every declaration is indented inside `namespace Companion` (rule 6).
  Lean does not indent, so a column-0 declaration inside a namespace and a root-level declaration
  are the same bytes to a line scanner; the lane's convention makes the difference visible. This
  is the clash class that U0 had to repair in the public lane — the companion must not inflict it.
* **The standard three axioms** — `propext`, `Quot.sound`, `Classical.choice` — with
  `sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler` banned, and audit completeness in both
  directions (rule 5). Over `Rat`/`ℂ`, mathlib forces choice; zero-choice is unattainable.
* **A content manifest** (`scripts/companion.manifest`) over every file in this lane except
  `.lake/` and the manifest itself (rule 8). Regenerate only when the change is intended:
  `find . -name .lake -prune -o -name companion.manifest -prune -o -type f -print | sort | xargs sha256sum | sed 's#\./##' > scripts/companion.manifest`
* **Pins are re-verified on every gate run**, not only at fetch time (rule 2): the sentinels in
  `scripts/companion-pins.txt` are the byte-level proof that the extracted upstream is the pinned
  one, and mathlib's own `lake-manifest.json` revs must equal the SHAs the fetch script downloads.
