#!/usr/bin/env bash
set -euo pipefail
out=$1
prefix=$2
case "$prefix" in research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/frontier/subtrees/[0-5]) ;; *) exit 2 ;; esac
ref=refs/heads/research/math-fleet/w117
export GIT_INDEX_FILE="$RUNNER_TEMP/w117-certs-index"
shopt -s nullglob
for attempt in {1..15}; do
  git fetch --quiet --no-tags --depth=1 origin "$ref"
  base=$(git rev-parse FETCH_HEAD)
  git read-tree "$base"
  count=0
  for file in "$out"/case-*.json.gz "$out"/tree.json "$out"/result.json; do
    [[ -f "$file" ]] || continue
    leaf=${file##*/}
    if [[ $leaf == case-* ]]; then
      name="$prefix/$leaf"
    else
      name="$prefix/$leaf"
    fi
    if git cat-file -e "$base:$name" 2>/dev/null; then continue; fi
    blob=$(git hash-object -w -- "$file")
    git update-index --add --cacheinfo "100644,$blob,$name"
    if [[ $leaf == case-* ]]; then count=$((count+1)); fi
  done
  tree=$(git write-tree)
  if [[ $tree == "$(git show -s --format=%T "$base")" ]]; then exit 0; fi
  head=$(git -c user.name='Math Fleet W117' -c user.email='41898282+github-actions[bot]@users.noreply.github.com' commit-tree "$tree" -p "$base" -m "Green17 H4: retain $count certified subcubes and an exhaustive binary split on a W02 frontier guard (global theorem open)")
  if git push --quiet origin "$head:$ref"; then echo "Saved verified case data at $head"; exit 0; fi
  sleep $((2+RANDOM%7))
done
exit 1
