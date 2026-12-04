#!/usr/bin/env bash
# This script runs inside the credential-free, network-disabled checker container.
set -uo pipefail
cd /repo || exit 2
overall=0
for kind in statements proofs; do
  if [[ "$kind" == proofs && "$overall" != 0 ]]; then
    echo "Skipped proof because the prerequisite statement did not pass." > /out/proofs.skipped
    break
  fi
  file="$kind/mo-455291.lean"
  lint_rc=0
  python3 -I /repo/tools/lint.py "$file" /repo/data/catalog.json > "/out/$kind.lint.json" 2> "/out/$kind.lint.stderr" || lint_rc=$?
  printf '%s\n' "$lint_rc" > "/out/$kind.lint.exit"
  check_rc=0
  bash /repo/tools/check.sh "$file" "/out/$kind.verdict.json" > "/out/$kind.check.stdout" 2> "/out/$kind.check.stderr" || check_rc=$?
  printf '%s\n' "$check_rc" > "/out/$kind.check.exit"
  if [[ "$lint_rc" != 0 || "$check_rc" != 0 ]] ||
      ! python3 -I -c 'import json,sys; sys.exit(json.load(open(sys.argv[1]))["verdict"] != "accepted")' "/out/$kind.verdict.json"; then
    overall=1
  fi
done
exit "$overall"
