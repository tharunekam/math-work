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
lean_version="$(lean --version)"
printf '%s\n' "$lean_version"
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB_PIN"

# Replay JaviSoto's accepted finite construction at its immutable upstream base.
# Replace the problem import and omit the differently typed final declaration.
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

start_receipt() {
  local file="$1" metadata="$2"
  {
    printf 'evidence=%s\ncanonical=%s\nformal=%s\nmathlib=%s\nlean=%s\n' \
      "$GITHUB_SHA" "$UPSTREAM_BASE" "$FORMAL_PIN" "$MATHLIB_PIN" "$lean_version"
    sha256sum "$file"
  } > "$metadata"
}

record_command() {
  local metadata="$1" output="$2"
  shift 2
  {
    printf 'cwd=%q\noutput=%q\ncommand=' "$PWD" "${output##*/}"
    printf ' %q' "$@"
    printf '\n'
  } | tee -a "$metadata" || return $?
  local -a status
  if "$@" 2>&1 | tee "$output"; then
    status=(0 0)
  else
    status=("${PIPESTATUS[@]}")
  fi
  printf 'command_exit=%s\nlog_exit=%s\n' "${status[@]}" >> "$metadata" || return $?
  if (( status[0] != 0 )); then return "${status[0]}"; fi
  return "${status[1]}"
}

audit_axioms() {
  python3 - "$@" <<'PYTHON'
from collections import Counter
from pathlib import Path
import re
import sys

source, log = map(Path, sys.argv[1:])
expected = Counter()
for line in source.read_text().splitlines():
    command = line.split("--", 1)[0].split()
    if command[:2] == ["#print", "axioms"]:
        if len(command) != 3:
            sys.exit(f"Unsupported #print axioms command in {source.name}: {line}")
        expected[command[2]] += 1
if not expected:
    sys.exit(f"No #print axioms commands in {source.name}")
if source.name == "FolkmanExact.lean" and not expected["W868.folkman_finite_from_accepted"]:
    sys.exit("Missing axiom check for the exact finite Folkman theorem")

output = log.read_text()
if re.search(r"\bsorryAx\b", output):
    sys.exit("Lean reported a dependency on sorryAx")
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = Counter()
for report in re.finditer(
    r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    output,
):
    name, body = report.groups()
    axioms = {item.strip() for item in (body or "").split(",") if item.strip()}
    if unexpected := axioms - allowed:
        sys.exit(f"{name} uses unapproved axioms: {sorted(unexpected)}")
    reports[name] += 1
    print(f"{name}: {', '.join(sorted(axioms)) or 'axiom-free'}")
if reports != expected:
    sys.exit(f"Axiom reports differ: missing {dict(expected - reports)}, extra {dict(reports - expected)}")
PYTHON
}

# Check all proposed files together, recording their exact content. A batch is
# accepted only when each file subsequently passes the stock checker.
for src in "${proposals[@]}"; do
  target="${src#"$worker"/}"
  mkdir -p "$canonical/${target%/*}"
  cp "$src" "$canonical/$target"
done
failed=0
for src in "${proposals[@]}"; do
  target="${src#"$worker"/}"
  slug="${target/\//_}"
  metadata="$receipts/$slug.receipt.txt"
  cd "$canonical"
  start_receipt "$target" "$metadata"
  result=0
  record_command "$metadata" "$receipts/$slug.log" env OMA_FC="$formal" \
    bash tools/check.sh "$target" "$receipts/$slug.json" || result=$?
  if (( result == 0 )); then
    record_command "$metadata" "$receipts/$slug.verdict.log" \
      jq -e '.verdict == "accepted"' "$receipts/$slug.json" || result=$?
  fi
  printf 'result_exit=%s\n' "$result" >> "$metadata"
  if (( result != 0 && failed == 0 )); then failed=$result; fi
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
  # Replay the complete Cayley theorem before the longer historical experiments.
  first="$worker/experiments/FiveWordSharpGap.lean"
  check_order=()
  if [[ -f "$first" ]]; then check_order+=("$first"); fi
  for src in "${drafts[@]}"; do
    if [[ "$src" != "$first" ]]; then check_order+=("$src"); fi
  done
  for src in "${check_order[@]}"; do
    label="$(basename "$src")"
    metadata="$receipts/$label.receipt.txt"
    start_receipt "$src" "$metadata"
    result=0
    mapfile -t imports < <(awk '
      $1 == "import" || ($1 == "public" && $2 == "import") {
        first = ($1 == "public" ? 3 : 2)
        for (i = first; i <= NF && $i !~ /^--/; i++) {
          # Lean core modules are provided by the pinned compiler, not Lake targets.
          if ($i != "all" && $i !~ /^(Init|Std|Lean)(\.|$)/) print $i
        }
      }
    ' "$src" | sort -u)
    if (( ${#imports[@]} )); then
      record_command "$metadata" "$receipts/$label.build.log" lake build "${imports[@]}" || result=$?
    fi
    if (( result == 0 )); then
      record_command "$metadata" "$receipts/$label.log" lake env lean \
        -DwarningAsError=true -DautoImplicit=false -DmaxRecDepth=8192 -DmaxHeartbeats=4000000 "$src" || result=$?
    fi
    if (( result == 0 )); then
      record_command "$metadata" "$receipts/$label.axioms.log" \
        audit_axioms "$src" "$receipts/$label.log" || result=$?
    fi
    printf 'result_exit=%s\n' "$result" >> "$metadata"
    if (( result != 0 && failed == 0 )); then failed=$result; fi
  done
fi
exit "$failed"
