#!/usr/bin/env bash
set -euo pipefail
out=$1
baseline=$2
dest='research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/frontier/historical-cover/terminal-certificates'
branch=refs/heads/research/math-fleet/w117
case "$DEPTH" in 9|12) ;; *) exit 2 ;; esac
case "$SHARD" in [0-7]) ;; *) exit 2 ;; esac
export GIT_INDEX_FILE="$RUNNER_TEMP/terminal-proof-index"
shopt -s nullglob
for attempt in {1..15}; do
  git fetch --quiet --no-tags --depth=1 origin "$branch"
  parent=$(git rev-parse FETCH_HEAD)
  git read-tree "$parent"
  count=0
  for f in "$out"/*.json.gz "$out/shard-$SHARD.json"; do
    [[ -f "$f" ]] || continue
    name=${f##*/}
    case "$name" in
      external-[0-9][0-9][0-9][0-9].json.gz|siblings-[0-9][0-9][0-9][0-9].json.gz)
        if [[ -f "$baseline/$name" ]]; then continue; fi
        target="$dest/$name";;
      "shard-$SHARD.json") target="$dest/stages/$DEPTH/$name";;
      *) exit 2;;
    esac
    if git cat-file -e "$parent:$target" 2>/dev/null; then continue; fi
    blob=$(git hash-object -w -- "$f")
    git update-index --add --cacheinfo "100644,$blob,$target"
    if [[ "$name" == *.gz ]]; then count=$((count+1)); fi
  done
  tree=$(git write-tree)
  if [[ "$tree" == "$(git show -s --format=%T "$parent")" ]]; then exit 0; fi
  commit=$(git -c user.name='Math Fleet W117' -c user.email='41898282+github-actions[bot]@users.noreply.github.com' commit-tree "$tree" -p "$parent" -m "Green17 H4: retain $count further independently replayed historical guards at depth $DEPTH in shard $SHARD (root open)")
  if git push --quiet origin "$commit:$branch"; then echo "Saved $commit"; exit 0; fi
  sleep $((2+RANDOM%6))
done
exit 1
