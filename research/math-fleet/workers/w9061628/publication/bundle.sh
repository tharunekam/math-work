#!/usr/bin/env bash
set -euo pipefail
workspace=$PWD
mkdir -p archive
cd canonical
test "$(git rev-parse HEAD)" = f174bf3fe32504980d836f7fc08fc0063673a3af
test "$(git rev-parse HEAD:reductions/oeis-a330073.R1.H1.R1.lean)" = 43b3d2c2dbbcd0565732d1d94a3d2a3466439379
test "$(git rev-parse HEAD:proofs)" = 959668faae163ba7b80fbb3ce63220358c2278cb
target=proofs/oeis-a330073.R1.H1.R1.H1.lean
mkdir -p proofs
cp "../evidence/research/math-fleet/workers/w9061628/proofs/oeis-a330073.R1.H1.R1.H1.lean" "$target"
test "$(git hash-object "$target")" = 4d9621b2afa70d63667e1005b064896fa78e84b9
git add --sparse "$target"
test "$(git diff --cached --name-only)" = "$target"
export GIT_AUTHOR_DATE=2026-12-08T11:02:00Z GIT_COMMITTER_DATE=2026-12-08T11:02:00Z
git -c user.name='Math Fleet' -c user.email='math-fleet@users.noreply.github.com' commit -m 'Prove uniform descent in the 143 A330073 residue classes'
git branch batch/w9061628-a330073-143-descent HEAD
head=$(git rev-parse HEAD)
tree=$(git rev-parse HEAD^{tree})
proofs=$(git rev-parse HEAD:proofs)
printf 'commit=%s tree=%s proofs=%s\n' "$head" "$tree" "$proofs" | tee ../archive/objects.txt
git diff --binary HEAD^ HEAD -- "$target" > ../archive/solution.patch
git bundle create ../archive/A330073.bundle refs/heads/batch/w9061628-a330073-143-descent ^HEAD^
git bundle verify ../archive/A330073.bundle 2>&1 | tee ../archive/bundle-verify.txt
git cat-file commit HEAD > ../archive/native-commit.txt
git diff-tree --no-commit-id --name-status -r HEAD > ../archive/paths.txt
cp "$target" ../archive/
cd "$workspace"
python3 -I evidence/research/math-fleet/workers/w9061628/publication/filings.py evidence/research/math-fleet/workers/w9061628/publication/targets.json
