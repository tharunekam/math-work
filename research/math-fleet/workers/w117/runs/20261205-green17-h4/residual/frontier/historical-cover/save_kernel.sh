#!/usr/bin/env bash
set -euo pipefail
out=$1
dest='research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/frontier/historical-cover/kernel'
branch=refs/heads/research/math-fleet/w117
export GIT_INDEX_FILE="$RUNNER_TEMP/history-kernel-index"
shopt -s nullglob
for attempt in {1..15}; do
  git fetch --quiet --no-tags --depth=1 origin "$branch"
  parent=$(git rev-parse FETCH_HEAD)
  git read-tree "$parent"
  count=0
  for path in "$out"/*.lean "$out"/*.receipt; do
    file=${path##*/}
    case "$file" in HistoricalPart[0-9][0-9].lean|HistoricalPart[0-9][0-9].receipt|HistoricalRemaining.lean|HistoricalRemaining.receipt|HistoricalMulti[0-9][0-9].lean|HistoricalMulti[0-9][0-9].receipt|HistoricalMultipath.lean|HistoricalMultipath.receipt) ;; *) exit 2 ;; esac
    target="$dest/$file"
    blob=$(git hash-object -w -- "$path")
    if old=$(git rev-parse --verify "$parent:$target" 2>/dev/null); then
      if [[ "$file" == *.lean && "$old" != "$blob" ]]; then echo "Different earlier source at $target"; exit 1; fi
      continue
    fi
    git update-index --add --cacheinfo "100644,$blob,$target"
    if [[ "$file" == *.receipt ]]; then count=$((count+1)); fi
  done
  tree=$(git write-tree)
  if [[ "$tree" == "$(git show -s --format=%T "$parent")" ]]; then exit 0; fi
  commit=$(git -c user.name='Math Fleet W117' -c user.email='41898282+github-actions[bot]@users.noreply.github.com' commit-tree "$tree" -p "$parent" -m "Green17 H4: preserve $count new ordinary Lean group checks for historical terminal guards (root open)")
  if git push --quiet origin "$commit:$branch"; then echo "Recorded $commit"; exit 0; fi
  sleep $((2+RANDOM%7))
done
exit 1
