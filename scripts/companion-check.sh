#!/bin/sh
# The cpm-lean-mathlib gate — one command, eight rules.
#
# GREEN requires ALL of:
#   1. no sorry/admit token in any Lean source of the lane;
#   2. THE PIN: exactly eleven `[[require]]` path blocks in lakefile.toml, no
#      url/rev/inputRev anywhere (no git require), no `"type": "git"` in
#      lake-manifest.json, every sentinel of scripts/companion-pins.txt matching
#      the extracted tree, and mathlib's own lake-manifest.json revs equal to the
#      SHAs scripts/companion-fetch.sh downloads;
#   3. OFFLINE BUILD: the upstream is extracted, and `lake build` succeeds with
#      the network forced to a dead proxy (a path-only manifest cannot fetch);
#   4. no `declaration uses 'sorry'` in the build log (a build reports one as a
#      WARNING, so only this rule turns it into a failure);
#   5. AXIOM AUDIT: Companion/Audit.lean runs; sorryAx / Lean.ofReduceBool /
#      Lean.trustCompiler are banned; every axiom printed is in
#      {propext, Quot.sound, Classical.choice}; and audit completeness holds in
#      both directions (every theorem of Companion/*.lean is audited, every
#      audit line names a theorem that exists);
#   6. NAMESPACE HYGIENE: every declaration is indented inside `namespace
#      Companion` — a declaration at column 0 could be a root-level name, which
#      is the clash class U0 had to repair in the public lane;
#   7. THE FENCE (no cross-import): the public lane imports neither `Companion`
#      nor `Mathlib`, its lakefile has no require, and its tree still matches
#      cpm-lean/scripts/cpm-lean.manifest byte for byte — the companion READS
#      the public lane and never dirties it;
#   8. the companion's own content manifest matches, and every probe under
#      notes/probes/ compiles standalone with no sorryAx.
#
# A FAIL names its symptom. The exit code is the verdict.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
PKGS="$ROOT/.lake/packages"
PUBLIC=$(cd "$ROOT/../cpm-lean" && pwd)
BUILD_LOG=/tmp/companion-build-gate.txt
AUDIT_LOG=/tmp/companion-audit.txt

fail() { echo "FAIL: $*" >&2; exit 1; }
pass() { echo "PASS  $*"; }

# The lane's own Lean sources: the root module and everything under Companion/.
# `.lake/` holds upstream, never ours, so it is never scanned by a rule; probes
# under notes/probes/ are rule 8's business (they must compile standalone), not
# rule 1's, so a probe may state a negative with a sorry-shaped construct the
# gate can see in its OUTPUT.
lean_files() { { printf '%s\n' ./Companion.lean; find Companion -name '*.lean' 2>/dev/null; } | sort; }

echo '=== rule 1: token ban (sorry / admit) ==='
FILES=$(lean_files)
[ -n "$FILES" ] || fail 'rule 1: no Lean source in the lane'
# Known false positive, accepted on purpose: this scans comments too, so a doc
# comment containing the word "sorry" fails the gate — do not weaken the ban.
# shellcheck disable=SC2086
if rg -n '\b(sorry|admit)\b' $FILES; then
  fail 'rule 1: a sorry/admit token in the Lean sources'
fi
pass 'rule 1: no sorry/admit token'

echo '=== rule 2: the pin (eleven path requires, no git, sentinels) ==='
nreq=$(rg -c '^\[\[require\]\]' lakefile.toml || true)
if [ "$nreq" != 11 ]; then
  fail "rule 2: lakefile.toml declares ${nreq:-0} requires, expected 11 (mathlib + its 8 deps + Cpm + Dcare)"
fi
if rg -n '^[[:space:]]*(url|rev|inputRev)[[:space:]]*=' lakefile.toml; then
  fail 'rule 2: a git-shaped require field (url/rev/inputRev) in lakefile.toml — the route is path-only'
fi
if [ ! -d "$PKGS/mathlib" ]; then
  fail 'rule 2: upstream is not fetched — run scripts/companion-fetch.sh (≈10 s); the ≈13 min closure build is what this gate then does once'
fi
python3 - "$ROOT" <<'PY' || exit 1
import json, re, sys
root = sys.argv[1]
p = json.load(open(f'{root}/lake-manifest.json'))
pkgs = p.get('packages', [])
want = {'mathlib', 'batteries', 'Qq', 'aesop', 'proofwidgets', 'importGraph',
        'LeanSearchClient', 'plausible', 'Cli', 'Cpm', 'Dcare'}
names = {x.get('name') for x in pkgs}
if names != want:
    print(f"FAIL: rule 2: lake-manifest.json packages are {sorted(names)}, expected {sorted(want)}", file=sys.stderr)
    sys.exit(1)
git = [x['name'] for x in pkgs if x.get('type') == 'git']
if git:
    print(f"FAIL: rule 2: lake-manifest.json has git packages: {git}", file=sys.stderr)
    sys.exit(1)
bad = [x['name'] for x in pkgs if x.get('type') != 'path']
if bad:
    print(f"FAIL: rule 2: lake-manifest.json packages not of type path: {bad}", file=sys.stderr)
    sys.exit(1)
# The fetch script's SHAs are the pin; mathlib's own manifest must agree, or the
# tarballs and the require graph describe different upstreams.
fetch = open(f'{root}/scripts/companion-fetch.sh').read()
sha = dict(re.findall(r'^SHA_([A-Za-z0-9_]+)=([0-9a-f]{40})$', fetch, re.M))
if len(sha) != 9:
    print(f"FAIL: rule 2: scripts/companion-fetch.sh carries {len(sha)} pinned SHAs, expected 9", file=sys.stderr)
    sys.exit(1)
ml = json.load(open(f'{root}/.lake/packages/mathlib/lake-manifest.json'))
for dep in ml.get('packages', []):
    n, rev = dep.get('name'), dep.get('rev')
    if n not in sha:
        print(f"FAIL: rule 2: mathlib requires {n}, which scripts/companion-fetch.sh does not pin", file=sys.stderr)
        sys.exit(1)
    if rev != sha[n]:
        print(f"FAIL: rule 2: mathlib's manifest pins {n} at {rev}, the fetch script at {sha[n]}", file=sys.stderr)
        sys.exit(1)
if len(ml.get('packages', [])) != 8:
    print(f"FAIL: rule 2: mathlib's manifest lists {len(ml.get('packages', []))} deps, expected 8", file=sys.stderr)
    sys.exit(1)
# The mathlib commit itself is recorded in the pins file's header line.
pins = open(f'{root}/scripts/companion-pins.txt').read()
m = re.search(r'^# mathlib-commit ([0-9a-f]{40})$', pins, re.M)
if not m:
    print("FAIL: rule 2: scripts/companion-pins.txt has no '# mathlib-commit <sha>' line", file=sys.stderr)
    sys.exit(1)
if m.group(1) != sha.get('mathlib'):
    print(f"FAIL: rule 2: the pins file names mathlib commit {m.group(1)}, the fetch script {sha.get('mathlib')}", file=sys.stderr)
    sys.exit(1)
print(f"    manifest: 11 path requires, 0 git; mathlib's 8 dep revs == the fetch script's SHAs; mathlib at {sha['mathlib'][:12]}")
PY
: > /tmp/companion-sentinels.txt
rg -v '^(#|$)' scripts/companion-pins.txt | while read -r pkg path want; do
  f="$PKGS/$pkg/$path"
  if [ ! -f "$f" ]; then
    echo "MISSING $pkg/$path" >> /tmp/companion-sentinels.txt
    continue
  fi
  got=$(sha256sum "$f" | awk '{print $1}')
  [ "$got" = "$want" ] || echo "MISMATCH $pkg/$path (want $want, got $got)" >> /tmp/companion-sentinels.txt
done
if [ -s /tmp/companion-sentinels.txt ]; then
  cat /tmp/companion-sentinels.txt >&2
  fail 'rule 2: a sentinel does not match the extracted tree — re-run scripts/companion-fetch.sh'
fi
nsent=$(rg -c -v '^(#|$)' scripts/companion-pins.txt)
pass "rule 2: 11 path requires, 0 git, $nsent sentinels match"

echo '=== rule 3: offline build ==='
if [ ! -f "$PKGS/mathlib/Mathlib.lean" ]; then
  fail 'rule 3: upstream is not fetched — run scripts/companion-fetch.sh (≈10 s), then re-run this gate; THIS gate then pays the ≈13 min closure build once'
fi
echo 'building the companion; the FIRST run builds mathlib'"'"'s closure from source'
echo 'once (MEASURED 788 s / 3049 targets on 32 cores, 3.4 GB) — afterwards it is seconds.'
# A path-only manifest cannot fetch, but a dead proxy makes that a measurement
# rather than an assumption: if lake reaches for the network, this build fails.
if ! http_proxy=http://127.0.0.1:9 https_proxy=http://127.0.0.1:9 \
     HTTP_PROXY=http://127.0.0.1:9 HTTPS_PROXY=http://127.0.0.1:9 \
     lake build > "$BUILD_LOG" 2>&1; then
  cat "$BUILD_LOG"
  fail 'rule 3: lake build (offline)'
fi
cat "$BUILD_LOG"
pass 'rule 3: lake build with the network forced dead'

echo '=== rule 4: no live sorry in the build log ==='
if rg -n "declaration uses 'sorry'" "$BUILD_LOG"; then
  fail 'rule 4: a declaration uses sorry'
fi
pass 'rule 4: no live sorry'

echo '=== rule 5: axiom audit (both directions) ==='
# The scan corpus is COMMENT-BLANKED. Lean reads `/- … -/` as a comment (nesting
# included), so a doc line that begins `theorem <name>` is not a declaration: as
# raw text it would be extracted as a theorem (demanding an audit line for
# nothing) and could hide a real one. Every other byte, and every line number, is
# preserved so a FAIL still reads against the source.
# The corpus is a per-run `mktemp -d`: a FIXED path was `rm -rf`'d at the start
# of every rule-5 run, so two concurrent gate runs deleted each other's scan
# corpus mid-scan. The trap removes it on every exit path.
SCAN_DIR=$(mktemp -d "${TMPDIR:-/tmp}/companion-scan.XXXXXX")
trap 'rm -rf "$SCAN_DIR"' EXIT
# The pre-pass tracks STRINGS and `--` LINE COMMENTS as well as block comments:
# a `/-` inside `"…"` or after `--` is not an opener, and blanking from it would
# hide the declarations that follow from the audit (the same escape class as a
# doc line). Escaped quotes (`\"`, `\\`) do not close a string.
# shellcheck disable=SC2086
python3 - "$SCAN_DIR" $FILES <<'PY'
import os, sys
out, paths = sys.argv[1], sys.argv[2:]
for path in paths:
    src = open(path, encoding='utf-8').read()
    res, i, depth = [], 0, 0
    in_str = in_line = False
    while i < len(src):
        ch = src[i]
        if depth:
            if ch == '\n':
                res.append('\n'); i += 1
            elif src.startswith('/-', i):
                depth += 1; i += 2; res.append('  ')
            elif src.startswith('-/', i):
                depth -= 1; i += 2; res.append('  ')
            else:
                res.append(' '); i += 1
        elif in_str:
            if ch == '\\' and i + 1 < len(src):
                res.append(src[i:i+2]); i += 2
            else:
                if ch == '"':
                    in_str = False
                res.append(ch); i += 1
        elif in_line:
            res.append(ch); i += 1
            if ch == '\n':
                in_line = False
        elif ch == '"':
            in_str = True; res.append(ch); i += 1
        elif src.startswith('--', i):
            in_line = True; res.append(src[i:i+2]); i += 2
        elif src.startswith('/-', i):
            depth += 1; i += 2; res.append('  ')
        else:
            res.append(ch); i += 1
    with open(os.path.join(out, path.replace('/', '_')), 'w', encoding='utf-8') as f:
        f.write(''.join(res))
PY
SCAN_FILES=$(find "$SCAN_DIR" -type f | sort)
# The name class is UNICODE-AWARE in BOTH directions, subscripts, primes and the
# `!`/`?` suffixes included: an ASCII-only class made a `_ℂ`-named theorem
# invisible both ways (MEASURED before the widening: 19 extracted, 23 audited —
# forward it escapes the audit, backward it escapes the existence check).
NAME='[\p{L}_][\p{L}\p{N}_\x27!?]*'
# shellcheck disable=SC2086
theorems=$(rg -o --no-filename -r '$1' \
  "^[[:space:]]*(?:@\[[^]]*\][[:space:]]*)*(?:protected |noncomputable |private )*(?:theorem|lemma)[[:space:]]+($NAME)[[:space:]]" $SCAN_FILES \
  | sort -u || true)
if [ -f Companion/Audit.lean ]; then
  if ! lake env lean Companion/Audit.lean > "$AUDIT_LOG" 2>&1; then
    cat "$AUDIT_LOG"
    fail 'rule 5: the axiom audit errored'
  fi
  cat "$AUDIT_LOG"
  if rg -n 'sorryAx' "$AUDIT_LOG"; then
    fail 'rule 5: sorryAx in an audited theorem'
  fi
  if rg -n 'Lean\.ofReduceBool|Lean\.trustCompiler' "$AUDIT_LOG"; then
    fail 'rule 5: Lean.ofReduceBool / trustCompiler (native_decide) in an audited theorem'
  fi
  outside=$(rg -o --no-filename 'depends on axioms: \[([^]]*)\]' -r '$1' "$AUDIT_LOG" \
    | tr ',' '\n' | sed 's/^ *//; s/ *$//' | sort -u \
    | rg -v '^(propext|Quot\.sound|Classical\.choice)$' || true)
  if [ -n "$outside" ]; then
    echo "$outside" >&2
    fail 'rule 5: an axiom outside the allowlist {propext, Quot.sound, Classical.choice}'
  fi
  # `-x -F` on both sides: the extracted name is a LITERAL (the class admits a
  # trailing `?`/`!`), so an unescaped interpolation would read `foo?` as the
  # regex `fo` + optional `o` and let the audit of `foo` mask a missing one.
  for t in $theorems; do
    if ! rg -q -x -F "#print axioms Companion.$t" Companion/Audit.lean; then
      fail "rule 5: theorem $t is not audited in Companion/Audit.lean"
    fi
  done
  for t in $(rg -o --no-filename -r '$1' "^#print axioms Companion\.($NAME)\$" Companion/Audit.lean | sort -u); do
    if ! printf '%s\n' $theorems | rg -q -x -F "$t"; then
      fail "rule 5: Companion/Audit.lean audits $t, which Companion/*.lean does not declare"
    fi
  done
  total=$(rg -c 'depends on axioms:|does not depend on any axioms' "$AUDIT_LOG" || echo 0)
  pass "rule 5: axiom audit + allowlist + completeness ($total audited, $(printf '%s\n' $theorems | wc -l | tr -d ' ') theorems)"
elif [ -n "$theorems" ]; then
  fail 'rule 5: a theorem is declared but Companion/Audit.lean does not exist'
else
  echo 'note: no theorem declared yet, so there is nothing to audit at this step.'
  echo '      The rule is live: the first theorem without an audit line FAILS it.'
  pass 'rule 5: axiom audit (0 theorems, 0 audited)'
fi

echo '=== rule 6: namespace hygiene (nothing outside namespace Companion) ==='
# Lean does not indent, so an unindented declaration inside `namespace Companion`
# and a root-level declaration are the same bytes to a line scanner. The lane's
# convention is therefore: every declaration is INDENTED under its namespace, and
# a column-0 declaration is the failure this rule exists to catch. Attributes and
# the `protected`/`noncomputable`/`private`/`unsafe` modifiers are accepted before
# the keyword (`@[simp] def ...` is still a declaration at column 0).
# shellcheck disable=SC2086
if rg -n '^(?:@\[[^]]*\][[:space:]]*)*(?:protected |noncomputable |private |unsafe )*(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque|axiom|macro|syntax|elab) ' $FILES; then
  fail 'rule 6: a declaration at column 0 — inside `namespace Companion` declarations are indented, so a column-0 one may be a root-level name'
fi
for f in $FILES; do
  # Companion/Audit.lean is a block of `#print axioms` lines, not declarations:
  # it names theorems that live (namespaced) in the files it imports.
  case "$f" in *Companion/Audit.lean) continue;; esac
  rg -q '^namespace Companion$' "$f" \
    || fail "rule 6: $f has no 'namespace Companion' block"
done
pass 'rule 6: every declaration is inside namespace Companion'

echo '=== rule 7: the fence (no cross-import, public lane read-only) ==='
PUB_FILES=$(find "$PUBLIC/Cpm" -name '*.lean'; printf '%s\n' \
  "$PUBLIC/Cpm.lean" "$PUBLIC/Audit.lean" "$PUBLIC/Bridge.lean")
# shellcheck disable=SC2086
if rg -n '^[[:space:]]*import[[:space:]]+(Companion|Mathlib)' $PUB_FILES; then
  fail 'rule 7: a public-lane file imports Companion or Mathlib — the fence runs both ways'
fi
if rg -n '^\[\[require\]\]|^[[:space:]]*require ' "$PUBLIC/lakefile.toml"; then
  fail 'rule 7: cpm-lean/lakefile.toml has a require — the public lane is pure core Lean'
fi
(cd "$PUBLIC" && find . -name .lake -prune -o -name cpm-lean.manifest -prune -o -type f -print \
  | LC_ALL=C sort | xargs sha256sum | sed 's#\./##') > /tmp/companion-public-now.txt
want=$(sha256sum "$PUBLIC/scripts/cpm-lean.manifest" | awk '{print $1}')
got=$(sha256sum /tmp/companion-public-now.txt | awk '{print $1}')
if [ "$want" != "$got" ]; then
  echo '--- cpm-lean/scripts/cpm-lean.manifest vs the public tree now (changed files) ---' >&2
  diff "$PUBLIC/scripts/cpm-lean.manifest" /tmp/companion-public-now.txt >&2 || true
  fail 'rule 7: the public lane differs from cpm-lean/scripts/cpm-lean.manifest — the companion must never dirty it'
fi
echo "$(wc -l < /tmp/companion-public-now.txt) files under cpm-lean match the public lane's manifest"
pass 'rule 7: no cross-import either way; the public lane is byte-identical to its manifest'

echo '=== rule 8: companion content manifest + probes ==='
find . -name .lake -prune -o -name companion.manifest -prune -o -type f -print \
  | LC_ALL=C sort | xargs sha256sum | sed 's#\./##' > /tmp/companion-manifest-now.txt
want=$(sha256sum scripts/companion.manifest | awk '{print $1}')
got=$(sha256sum /tmp/companion-manifest-now.txt | awk '{print $1}')
if [ "$want" != "$got" ]; then
  echo '--- scripts/companion.manifest vs the tree now (changed files) ---' >&2
  diff scripts/companion.manifest /tmp/companion-manifest-now.txt >&2 || true
  echo 'regenerate only when the change is intended:' >&2
  echo '  find . -name .lake -prune -o -name companion.manifest -prune -o -type f -print \' >&2
  echo '    | sort | xargs sha256sum | sed "s#\./##" > scripts/companion.manifest' >&2
  fail 'rule 8: cpm-lean-mathlib differs from scripts/companion.manifest'
fi
echo "$(wc -l < /tmp/companion-manifest-now.txt) files under cpm-lean-mathlib match the companion manifest"
nlean=0
if [ -d notes/probes ]; then
  for p in notes/probes/*.lean; do
    [ -e "$p" ] || continue
    if ! lake env lean "$p" > /tmp/companion-probe.txt 2>&1; then
      cat /tmp/companion-probe.txt
      fail "rule 8: the probe $p does not compile standalone"
    fi
    if rg -n 'sorryAx' /tmp/companion-probe.txt; then
      fail "rule 8: sorryAx in the probe $p"
    fi
    if rg -n "declaration uses 'sorry'" /tmp/companion-probe.txt; then
      fail "rule 8: a declaration in the probe $p uses sorry"
    fi
    nlean=$((nlean + 1))
  done
fi
if [ "$nlean" -eq 0 ]; then
  echo 'note: no notes/probes/*.lean yet — a probe a later unit cites MUST live'
  echo '      there and MUST compile under this rule.'
else
  pass "rule 8: $nlean Lean probe(s) compile standalone"
fi
pass 'rule 8: companion content manifest'

echo
echo 'ALL 8 RULES PASS'
