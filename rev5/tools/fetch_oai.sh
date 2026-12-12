#!/bin/sh
# Experiment 007, revision 5: fetch the files of openai/math that this package compiles.
#
# The files listed in tools/oai_manifest.sha256 (the 569 Lean files of the transitive import closure
# of OAI.NumberTheory.ABC.Effective.Main, the challenge file ComparatorChallenges/EffectiveABC.lean
# with its configuration, and the licence) are taken from the public repository openai/math at the
# pinned commit below, by a shallow fetch without file contents followed by a sparse checkout of
# exactly these paths.  Their SHA-256 sums are checked against the manifest, then they are copied
# to oai/ (the prefix lean/ removed; LICENSE becomes oai/LICENSE) and checked again there.
#
# The files are licensed under the Apache License 2.0 (oai/LICENSE) and are not changed.  They
# are not committed to this repository; oai/ and .oai-src/ are listed in .gitignore.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
COMMIT=0a7d702ba75db81ba09de7600adeefcd637588c1
URL=https://github.com/openai/math.git
MANIFEST="$HERE/tools/oai_manifest.sha256"
SRC="$HERE/.oai-src"

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi
}

if [ ! -d "$SRC/.git" ]; then
  git init -q "$SRC"
  git -C "$SRC" remote add origin "$URL"
fi
git -C "$SRC" config core.sparseCheckout true
git -C "$SRC" config core.sparseCheckoutCone false
awk '{print "/" $2}' "$MANIFEST" > "$SRC/.git/info/sparse-checkout"
git -C "$SRC" fetch -q --depth 1 --filter=blob:none origin "$COMMIT"
git -C "$SRC" -c advice.detachedHead=false checkout -q --force "$COMMIT"
test "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT" || { echo "fetch_oai: wrong commit"; exit 1; }

(cd "$SRC" && sha256 -c "$MANIFEST" > /dev/null) ||
  { echo "fetch_oai: a fetched file does not have the SHA-256 sum of the manifest"; exit 1; }

rm -rf "$HERE/oai"
awk '{print $2}' "$MANIFEST" | while read -r p; do
  case "$p" in
    lean/*) dst="$HERE/oai/${p#lean/}" ;;
    *) dst="$HERE/oai/$p" ;;
  esac
  mkdir -p "$(dirname "$dst")"
  cp "$SRC/$p" "$dst"
done
sed 's#  lean/#  #' "$MANIFEST" > "$HERE/oai/MANIFEST.sha256"
(cd "$HERE/oai" && sha256 -c MANIFEST.sha256 > /dev/null) ||
  { echo "fetch_oai: a copied file does not have the SHA-256 sum of the manifest"; exit 1; }
echo "fetch_oai: $(wc -l < "$MANIFEST" | tr -d ' ') files of openai/math at $COMMIT fetched and checked"
