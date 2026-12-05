#!/usr/bin/env bash
set -euo pipefail
out=$1
dest='research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/frontier/historical-cover/initial-cases'
ref=refs/heads/research/math-fleet/w117
export GIT_INDEX_FILE="$RUNNER_TEMP/initial-index"
shopt -s nullglob
for attempt in {1..15}; do
  git fetch --no-tags --quiet --depth=1 origin "$ref"
  parent=$(git rev-parse FETCH_HEAD)
  git read-tree "$parent"
  for receipt in "$out"/initial-[0-2][0-9].receipt; do
    name=${receipt##*/}
    stem=${name%.receipt}
    wanted=$(python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print(r["independent_check"]["compressed_sha256"] if r["original_refuted"] else "-")' "$receipt")
    files=("$receipt")
    if [[ "$wanted" != "-" ]]; then
      proof="$out/$stem.json.gz"
      echo "$wanted  $proof" | sha256sum -c -
      files+=("$proof")
    fi
    for file in "${files[@]}"; do
      target="$dest/${file##*/}"
      if git cat-file -e "$parent:$target" 2>/dev/null; then continue; fi
      blob=$(git hash-object -w -- "$file")
      git update-index --add --cacheinfo "100644,$blob,$target"
    done
  done
  tree=$(git write-tree)
  if [[ "$tree" == "$(git show -s --format=%T "$parent")" ]]; then exit 0; fi
  commit=$(git -c user.name='Math Fleet W117' -c user.email='41898282+github-actions[bot]@users.noreply.github.com' commit-tree "$tree" -p "$parent" -m "Green17 H4: checkpoint initial-cube solver results after independent original-formula replay")
  if git push --quiet origin "$commit:$ref"; then echo "Saved $commit"; exit 0; fi
  sleep $((2+RANDOM%6))
done
exit 1
