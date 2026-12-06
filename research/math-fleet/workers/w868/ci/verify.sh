#!/usr/bin/env bash
set -euo pipefail
shopt -s nullglob

cd "${GITHUB_WORKSPACE:?}"
worker="$GITHUB_WORKSPACE/evidence/research/math-fleet/workers/w868"
canonical="$GITHUB_WORKSPACE/canonical"
formal="$GITHUB_WORKSPACE/formal"
receipts="$GITHUB_WORKSPACE/receipts"
mkdir -p "$receipts"
exec > >(tee "$receipts/run.log") 2>&1
trap 'printf "%s\n" "$?" > "$receipts/exit.txt"' EXIT

for checkout in evidence canonical formal; do
  printf '%s %s\n' "$checkout" "$(git -C "$checkout" rev-parse HEAD)"
done
test "$(git -C evidence rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git -C canonical rev-parse HEAD)" = "$UPSTREAM_BASE"
test "$(git -C formal rev-parse HEAD)" = "$FORMAL_PIN"
test "$(jq -r .meta.upstreamCommit canonical/data/catalog.json)" = "$FORMAL_PIN"
test "$(cat formal/lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(jq -r '.packages[] | select(.name == "mathlib") | .rev' formal/lake-manifest.json)" = "$MATHLIB_PIN"

installer=evidence/cleanup/issue84-divisor-density-proof-review/checker/elan-init.sh
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $installer" | sha256sum -c
bash "$installer" -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd "$formal"
lean --version
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB_PIN"

# Replay JaviSoto's accepted finite construction at its immutable upstream base.
# Only its final, differently typed submission declaration is omitted.
accepted_path=proofs/Erdos596.erdos_596.variants.K4_K3_finite_ramsey.lean
git -C "$canonical" show "$UPSTREAM_BASE:$accepted_path" > "$receipts/folkman-upstream.lean"
echo "6bf8490e98e6edca31c17a25b3ff7fb24bc65916daa620771cb867ff58be4a33  $receipts/folkman-upstream.lean" | sha256sum -c
python3 - "$receipts/folkman-upstream.lean" "$worker/ci/FolkmanFromAccepted.lean.inc" "$worker/experiments/FolkmanExact.lean" <<'PYTHON'
from pathlib import Path
import sys

accepted, suffix, target = map(Path, sys.argv[1:])
construction, marker, _ = accepted.read_text().partition("theorem OMA.solution :")
if not marker or "private theorem folkman_of_indices" not in construction:
    raise ValueError("unexpected upstream finite Folkman source")
construction = construction.replace(
    "import FormalConjectures.ErdosProblems.«596»",
    "import FormalConjectures.ErdosProblems.«595»",
    1,
)
target.write_text(construction + suffix.read_text())
PYTHON
cp "$worker/experiments/FolkmanExact.lean" "$receipts/FolkmanExact.lean"

drafts=("$worker"/experiments/*.lean)
proposals=("$worker"/reductions/Erdos595.erdos_595*.lean "$worker"/proofs/Erdos595.erdos_595*.lean)
if (( ${#drafts[@]} + ${#proposals[@]} == 0 )); then
  echo "Missing Erdős 595 Lean source in experiments, reductions or proofs" >&2
  exit 1
fi

# Check all proposed files together, recording their exact content. A batch is
# accepted only when each file subsequently passes the stock checker.
for src in "${proposals[@]}"; do
  target="${src#"$worker"/}"
  mkdir -p "$canonical/${target%/*}"
  cp "$src" "$canonical/$target"
done
for src in "${proposals[@]}"; do
  target="${src#"$worker"/}"
  slug="${target/\//_}"
  (cd "$canonical" && sha256sum "$target")
  printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$target" "$receipts/$slug.json"
  (cd "$canonical" && OMA_FC="$formal" bash tools/check.sh "$target" "$receipts/$slug.json")
  cat "$receipts/$slug.json"
  jq -e '.verdict == "accepted"' "$receipts/$slug.json" >/dev/null
done

if (( ${#drafts[@]} )); then
  # Independent drafts can import either the original problem or its registered
  # reductions. Mirror only the Erdős 595 reductions in this private checkout.
  cd "$formal"
  if ! grep -Fqx 'name = "OMAReductions"' lakefile.toml; then
    cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
TOML
  fi
  cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "W868Draft"
globs = ["W868Draft.+"]
TOML
  mkdir -p OMAReductions W868Draft
  cp "${drafts[@]}" W868Draft/
  for src in "$canonical"/reductions/Erdos595.erdos_595*.lean; do
    module="$(basename "$src" .lean)"
    cp "$src" "OMAReductions/R_${module//./_}.lean"
  done
  failed=0
  for src in "${drafts[@]}"; do
    label="$(basename "$src")"
    sha256sum "$src"
    mapfile -t imports < <(awk '$1 == "import" {for(i=2;i<=NF && $i !~ /^--/;i++) print $i}' "$src" | sort -u)
    if (( ${#imports[@]} )); then
      if ! lake build "${imports[@]}"; then
        echo "Dependency build failed for $label"
        failed=1
        continue
      fi
    fi
    printf 'lake env lean -DwarningAsError=true -DautoImplicit=false %q\n' "$src"
    if ! lake env lean -DwarningAsError=true -DautoImplicit=false "$src" 2>&1 | tee "$receipts/$label.log"; then
      failed=1
      continue
    fi
    if grep -wq sorryAx "$receipts/$label.log"; then
      echo "Dependency on sorryAx in $label" >&2
      failed=1
    fi
  done
  exit "$failed"
fi
