#!/usr/bin/env bash
# Run one of sixteen disjoint prefix classes of one prescribed 25-cell star.
set -euo pipefail
piece=$1
[[ "$piece" =~ ^([0-9]|1[0-5])$ ]]
branch=research/math-fleet/w112
registry=research/agent-operations/CONTROL.json
lane=research/lefttosolve/mo-364725/stellar-coarse
prefix="$lane/search25/receipts/link08-piece-$(printf '%02d' "$piece")"
owner=w112-mo364725-nonorientable-20261205t0706z
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

check_owner() {
  git fetch -q --depth=1 --filter=blob:none origin +refs/heads/agent-operations:refs/remotes/origin/authorized-w112
  git show "refs/remotes/origin/authorized-w112:$registry" |
    jq -e --arg run "$owner" '.tasks["lefttosolve:mo-364725"] | select(.generation==2 and .run_id==$run and .phase=="work" and (.expires_at|fromdateiso8601)>now)' >/dev/null
}
latest() {
  git fetch -q --depth=1 --filter=blob:none origin "+refs/heads/$branch:refs/remotes/origin/search25-w112" >&2
  git rev-parse refs/remotes/origin/search25-w112
}
head=$(latest)
if git cat-file -e "$head:$prefix/receipt.json" 2>/dev/null; then
  echo "Completed piece $piece is already durable."
  exit 0
fi
if ! check_owner; then echo "The recorded generation is no longer the live root owner."; exit 0; fi
printf '%s\n' '8 14 22 26 28 97 161 193 224' > "$work/link.txt"
"$RUNNER_TEMP/w112-search25" 25 "$piece" 16 < "$work/link.txt" > "$work/search.log" 2> "$work/cores.txt"
python3 "$lane/search25/verify_piece.py" "$work" "$piece" "$GITHUB_SHA"
gzip -n -c "$work/cores.txt" > "$work/cores.txt.gz"
{
  echo "g++ -O3 -std=c++20 $lane/minimum_star.cpp -o w112-search25"
  echo "w112-search25 25 $piece 16 < link.txt"
  echo "python3 $lane/search25/verify_piece.py DIRECTORY $piece $GITHUB_SHA"
  g++ --version | head -1
  python3 --version
  echo "action_run=$GITHUB_RUN_ID attempt=$GITHUB_RUN_ATTEMPT"
} > "$work/command.txt"
git config user.name 'github-actions[bot]'
git config user.email '41898282+github-actions[bot]@users.noreply.github.com'
for attempt in 1 2 3 4 5 6; do
  head=$(latest)
  if git cat-file -e "$head:$prefix/receipt.json" 2>/dev/null; then exit 0; fi
  if ! check_owner; then echo "The original root ownership changed during this calculation."; exit 0; fi
  export GIT_INDEX_FILE="$work/index"
  git read-tree "$head"
  for name in link.txt search.log cores.txt.gz command.txt receipt.json; do
    blob=$(git hash-object -w "$work/$name")
    git update-index --add --cacheinfo "100644,$blob,$prefix/$name"
  done
  result=$(git commit-tree "$(git write-tree)" -p "$head" -m "MO364725: checkpoint verified 25-cell fixed-star piece $piece of 16; 0 new Lean holes")
  if git push -q origin "$result:refs/heads/$branch"; then
    expected_receipt=$(git hash-object "$work/receipt.json")
    for delay in 1 2 3 5 8 13; do
      accepted=$(latest)
      if found=$(git rev-parse --verify "$accepted:$prefix/receipt.json" 2>/dev/null); then
        test "$found" = "$expected_receipt"
        exit 0
      fi
      sleep "$delay"
    done
    echo "Pushed receipt was not yet visible from the remote read replica." >&2
    exit 1
  fi
  sleep "$attempt"
done
exit 1
