#!/bin/sh
# scripts/companion-fetch.sh — the ONE-TIME fetch of the companion's upstream.
#
# WHY TARBALLS: lake's own git is REFUSED in this container (MEASURED: `lake
# update` on a git require -> "external command 'git' exited with code 1"), and
# mathlib's olean cache is dead too (the Cache tool needs git to hash a file, so
# `lake exe cache get` -> "failed to fetch cache"). So mathlib and its eight
# deps arrive as codeload tarballs at PINNED commits (~39 MB, ~7 s MEASURED),
# extracted into .lake/packages/<name>/ and declared as PATH requires in
# lakefile.toml — which overrides mathlib's own git requires. `lake update`
# then resolves with zero git and writes an all-path lake-manifest.json.
#
# IDEMPOTENT: a cached tarball is not re-downloaded and an extracted package is
# not re-extracted, so a re-run is cheap and a reviewer can re-run it safely.
#
# EXIT: 0 only if every sentinel in scripts/companion-pins.txt matches AND
# lake-manifest.json is all-path with the eleven requires.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

# The pin: mathlib at tag v4.35.0 and its eight deps at the revs in mathlib's
# own lake-manifest.json. Rule 2 of companion-check.sh re-reads THESE values out
# of this script and compares them with mathlib's manifest, so the two can never
# drift apart silently.
SHA_mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679
SHA_batteries=66e469188fe07963e5cf666c7d4433f45b8131c5
SHA_Qq=dce0ad79c486cb1fb504af04f953c3466b0c6db8
SHA_aesop=4a174c490d8707121c4a9290800489f105d85e07
SHA_proofwidgets=df72b022e558978a1c50264cfc4d7fec86fa8e04
SHA_importGraph=a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93
SHA_LeanSearchClient=d6b4c7be5be75ec4917c873ac50c756dc1436372
SHA_plausible=dfa4f38190d07c37e315953e08b90fe2d95b3c24
SHA_Cli=c24fe6078c630e89b489bffe59b3e20ac30d12c8

# name:repositorio (the tarball URL) — a repo name is not always the package
# name, so the mapping is explicit rather than derived.
PKGS="mathlib:leanprover-community/mathlib4
batteries:leanprover-community/batteries
Qq:leanprover-community/quote4
aesop:leanprover-community/aesop
proofwidgets:leanprover-community/ProofWidgets4
importGraph:leanprover-community/import-graph
LeanSearchClient:leanprover-community/LeanSearchClient
plausible:leanprover-community/plausible
Cli:leanprover/lean4-cli"

pkgs_dir="$ROOT/.lake/packages"
tarball_dir="$ROOT/.lake/tarballs"
mkdir -p "$pkgs_dir" "$tarball_dir"

echo "==> fetching mathlib + 8 deps at pinned commits into .lake/packages/"
for spec in $PKGS; do
  name=${spec%%:*}
  repo=${spec#*:}
  eval "sha=\$SHA_$name"
  dir="$pkgs_dir/$name"
  tarball="$tarball_dir/$name.tar.gz"
  if [ -f "$dir/lean-toolchain" ]; then
    echo "    $name: already extracted at $dir (cached)"
    continue
  fi
  if [ ! -s "$tarball" ]; then
    url="https://codeload.github.com/$repo/tar.gz/$sha"
    echo "    $name: GET $url"
    curl -fsSL --retry 3 --retry-delay 2 -o "$tarball.tmp" "$url" \
      || { echo "FAIL: companion-fetch: the $name tarball did not download" >&2; exit 1; }
    mv "$tarball.tmp" "$tarball"
  fi
  rm -rf "$dir"
  mkdir -p "$dir"
  tar xzf "$tarball" -C "$dir" --strip-components=1 \
    || { echo "FAIL: companion-fetch: the $name tarball did not extract" >&2; exit 1; }
  echo "    $name: extracted $(du -sh "$dir" | cut -f1) at $(echo "$sha" | cut -c1-12)"
done

echo "==> verifying sentinels (scripts/companion-pins.txt)"
: > /tmp/companion-sentinel.txt
rg -v '^(#|$)' scripts/companion-pins.txt | while read -r pkg path want; do
  f="$pkgs_dir/$pkg/$path"
  if [ ! -f "$f" ]; then
    echo "MISSING $pkg/$path" >> /tmp/companion-sentinel.txt
    continue
  fi
  got=$(sha256sum "$f" | awk '{print $1}')
  if [ "$got" != "$want" ]; then
    echo "MISMATCH $pkg/$path" >> /tmp/companion-sentinel.txt
    echo "         want $want" >> /tmp/companion-sentinel.txt
    echo "         got  $got" >> /tmp/companion-sentinel.txt
  fi
done
if [ -s /tmp/companion-sentinel.txt ]; then
  cat /tmp/companion-sentinel.txt >&2
  echo "FAIL: companion-fetch: a sentinel does not match — the upstream tree is not the pinned one" >&2
  exit 1
fi
nsent=$(rg -c -v '^(#|$)' scripts/companion-pins.txt)
echo "    $nsent sentinels match"

# lake update RESOLVES the requires; it EXITS 1 at mathlib's post-update hook
# (`lake exe cache get`, which needs git) even on success — MEASURED. So the
# verdict is the MANIFEST, not the exit code.
echo "==> lake update (exit 1 at mathlib's post-update hook is expected)"
lake update > /tmp/companion-update.txt 2>&1 || true
tail -n 3 /tmp/companion-update.txt | sed 's/^/    /'

python3 - <<'PY'
import json, sys
p = json.load(open('lake-manifest.json'))
pkgs = p.get('packages', [])
if len(pkgs) != 11:
    print(f"FAIL: companion-fetch: lake-manifest.json has {len(pkgs)} packages, expected 11")
    sys.exit(1)
git = [x['name'] for x in pkgs if x.get('type') == 'git']
if git:
    print(f"FAIL: companion-fetch: lake-manifest.json still has git packages: {git}")
    sys.exit(1)
print("    11 path requires resolved, 0 git")
PY

echo
echo "companion-fetch: OK — upstream at its pins, lake-manifest.json all-path."
echo "                 next: bash scripts/companion-check.sh"
