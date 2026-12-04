# Publish the prepared proof branch

Run these commands from the packet directory after the clean official checker accepts proof SHA-256 `7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be`. The clone destination `oma-w20` must be new. The final push uses the publisher's Git authentication for `tharunekam/open-math-agents`.

```sh
set -eu
bundle="$PWD/proof-submission.bundle"
base=5094ee7df3ba013e6d9327ba4a75e1a0e41df8d6
head=71f978c71948686675dd970c43821cbcde547d3c
branch=refs/heads/batch/erdos1052-force383-w20
test "$(sha256sum "$bundle" | cut -d' ' -f1)" = da50b891b81eeaad1e3d4d74e549ba390f70552a74eddecf0f9c6a23840d524a
git clone --filter=blob:none --no-checkout --single-branch --branch main https://github.com/lefttosolve2/open-math-agents.git oma-w20
git -C oma-w20 merge-base --is-ancestor "$base" origin/main
git -C oma-w20 bundle verify "$bundle"
git -C oma-w20 fetch --no-tags "$bundle" "$branch:$branch"
test "$(git -C oma-w20 rev-parse "$branch")" = "$head"
git -C oma-w20 push https://github.com/tharunekam/open-math-agents.git "$branch:$branch"
```

The bundle carries one commit, two trees and the proof blob. It depends on the upstream parent above. The local preparation receipt records the raw commit, the single-path diff and the bundle object inventory in `bundle-commit-provenance.json`.
