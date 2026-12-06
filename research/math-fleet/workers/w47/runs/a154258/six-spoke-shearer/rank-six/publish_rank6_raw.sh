#!/usr/bin/env bash
set -euo pipefail
out="$1"
branch='research/math-fleet/w47'
root='research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/rank-six'
(cd "$out"; sha256sum -c raw-recovery-SHA256SUMS)
git config user.name 'math-work verification'
git config user.email '41898282+github-actions[bot]@users.noreply.github.com'
while read -r hash name; do
  done_push=0
  for attempt in 1 2 3 4; do
    git fetch --no-tags origin refs/heads/agent-operations
    git show FETCH_HEAD:research/agent-operations/CONTROL.json | python3 -c 'import sys,json,datetime as d; t=json.load(sys.stdin)["tasks"]["lefttosolve:oeis-a154258"]; assert t["run_id"]=="w47-a154258-20261204" and t["generation"]==4 and t["phase"]=="work" and d.datetime.fromisoformat(t["expires_at"])>d.datetime.now(d.timezone.utc), "W47 lease changed or expired; archive only"'
    git fetch --no-tags origin "refs/heads/$branch"
    git checkout --detach FETCH_HEAD
    dst="$root/$name"
    if test -f "$dst"; then
      echo "$hash  $dst" | sha256sum -c -
      done_push=1
      break
    fi
    cp "$out/$name" "$dst"
    echo "$hash  $dst" | sha256sum -c -
    git add -- "$dst"
    git commit -m "Restore SHA256-pinned W47 raw rank-six table: $name"
    if git push origin "HEAD:refs/heads/$branch"; then
      done_push=1
      break
    fi
    # No force; reset only this isolated runner's checkout and re-read registry.
    git reset --hard HEAD
  done
  test "$done_push" = 1
done < "$out/raw-recovery-SHA256SUMS"
