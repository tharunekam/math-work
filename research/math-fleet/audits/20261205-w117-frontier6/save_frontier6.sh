#!/usr/bin/env bash
set -euo pipefail
file=$1
name=${file##*/}
case "$name" in case-r*.json.gz|tree.json|shard-[0-7].json) ;; *) exit 2;; esac
test -f "$file"
ref=refs/heads/research/math-fleet/aux-w117-frontier6
path=research/math-fleet/audits/20261205-w117-frontier6/certificates/"$name"
export GIT_INDEX_FILE="$RUNNER_TEMP/f6-index-$F6_SHARD"
for attempt in {1..25}; do
  git fetch --quiet --depth=1 --no-tags origin "$ref"
  parent=$(git rev-parse FETCH_HEAD)
  blob=$(git hash-object -w "$file")
  if existing=$(git rev-parse --verify "$parent:$path" 2>/dev/null); then
    test "$existing" = "$blob"
    exit 0
  fi
  git read-tree "$parent"
  git update-index --add --cacheinfo "100644,$blob,$path"
  tree=$(git write-tree)
  commit=$(git -c user.name="Math Fleet W117" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" commit-tree "$tree" -p "$parent" -m "Green17 H4 frontier 6: preserve original-source $name; full root open")
  if git push --quiet origin "$commit:$ref"; then echo "$name $blob $commit"; exit 0; fi
  sleep $((1+RANDOM%5))
done
exit 1
