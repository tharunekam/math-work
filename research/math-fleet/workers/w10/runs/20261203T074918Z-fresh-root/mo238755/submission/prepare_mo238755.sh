#!/usr/bin/env bash
# Stage the reviewed bytes in an existing open-math-agents checkout.
# Usage: bash prepare_mo238755.sh CHECKOUT [Counterexample.lean]
# This preparation script makes no remote writes.
set -euo pipefail

if (( $# < 1 || $# > 2 )); then
  echo "Usage: bash prepare_mo238755.sh CHECKOUT [Counterexample.lean]" >&2
  exit 2
fi

candidate_sha=45dc6b72eb110f162c7327f054620e870be08bd44ded26292b8d612cb2e69cad
statement_sha=203232eefcd8f0e2b8ee461ed326515146342e873e057d03efc1de82aabcd8cf
evidence_commit=3dfe4f6a69cfdbc0f446ff9aac3be3ada612ed49
evidence_path=research/math-fleet/workers/w10/runs/20261203T074918Z-fresh-root/mo238755/Counterexample.lean
checkout=$(cd -- "$1" && pwd -P)
candidate_path="$checkout/proofs/mo-238755.lean"
prerequisite_path="$checkout/statements/mo-238755.lean"

digest() {
  python3 - "$1" <<'PY'
import hashlib
from pathlib import Path
import sys
print(hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest())
PY
}

[[ "$(git -C "$checkout" rev-parse --show-toplevel)" == "$checkout" ]] || {
  echo "Give the top-level directory of the submission checkout." >&2
  exit 1
}
[[ -f "$checkout/tools/oma.sh" && -f "$prerequisite_path" ]] || {
  echo "The submission checkout must contain the upstream client and prerequisite." >&2
  exit 1
}
[[ "$(digest "$prerequisite_path")" == "$statement_sha" ]] || {
  echo "The checked statement and this checkout's statement differ. Recheck the target before publishing." >&2
  exit 1
}

mkdir -p -- "$checkout/proofs"
staged_source=$(mktemp "$checkout/proofs/.mo238755-source.XXXXXXXX")
trap 'rm -f -- "$staged_source"' EXIT
if (( $# == 2 )); then
  cat -- "$2" > "$staged_source"
else
  gh api --method GET -H 'Accept: application/vnd.github.raw+json' \
    "repos/tharunekam/math-work/contents/$evidence_path?ref=$evidence_commit" > "$staged_source"
fi
[[ "$(digest "$staged_source")" == "$candidate_sha" ]] || {
  echo "Candidate bytes differ from the verified source." >&2
  exit 1
}

if [[ -e "$candidate_path" || -L "$candidate_path" ]]; then
  [[ -f "$candidate_path" && ! -L "$candidate_path" ]] && cmp -s -- "$staged_source" "$candidate_path" || {
    echo "The destination already contains a different file. It was preserved." >&2
    exit 1
  }
else
  chmod 0644 "$staged_source"
  ln -- "$staged_source" "$candidate_path"
fi
echo "Prepared proofs/mo-238755.lean ($candidate_sha)."
echo "In the publication checkout, the upstream client checks and submits the single proof with:"
echo "  OMA_BATCH=0 tools/oma.sh submit mo-238755"
