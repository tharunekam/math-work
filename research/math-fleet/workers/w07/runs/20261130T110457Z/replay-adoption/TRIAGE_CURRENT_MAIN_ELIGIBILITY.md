# Current-main eligibility for the accepted R47.H1 repair

**Registration and checker compatibility pass at main `86dc546371dc9a41ca4c4f7bc791dcef991ba2d9`.** No matching canonical or exact-target PR was observed. One duplication gate remains explicit: the canonical proof file's absence at this main commit could not be independently checked because its immutable proofs-tree read was unavailable on two bounded attempts.

This is a point-in-time read-only review in **tharunekam/open-math-agents**, recorded 2026-11-30 11:13:21 UTC. It does not assign a target, publish a proof, transfer an earlier native verdict, or certify a future PR head.

## Exact registered target

Target: `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`.

The current parent, `reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean`, has Git blob `39c3b79102e2499a996e5e54c6b69e6782e95088`, SHA256 `33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb`, and 3189 bytes. Its complete bytes and literal H1 declaration match frozen checker `e191f84ed55c2358d609a1160837cbc1397e06bd`. The accepted guard continues to name that exact registered H1:

```lean
example : _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1 := _root_.OMA.solution
```

This is the registered H1 step, with no conclusion that the whole parent or Erdos1052 is proved.

## Current checker and dependency contract

Every listed current-main file matches the previously accepted contract. Each raw UTF-8 Git blob was recomputed and checked during this read-only review.

| File | Git blob | SHA256 |
|---|---|---|
| tools/check.sh | `0863c4994bab16c572c45e96c10ce850144e9a47` | `566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6` |
| tools/lint.py | `914bb07844255fbc60d56444be5cb9542ddf0823` | `6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee` |
| tools/oma_audit.lean | `88d66374165cc645261df6e5549d4f2570cbef80` | `a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c` |
| data/catalog.json | `dfdf3b5d704e110e83e6559721093cfcd7b338d3` | `ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f` |
| .github/workflows/check-proof.yml | `4fae001ee37ca1939c5f26e07aab927b2a77c91f` | `d54aad9353af153e01b1475f1ddc67f78912a7be6299bf2464f7ce9883fb511b` |

The current catalog selects immutable dependency commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The previously reviewed accepted run binds Lean 4.33.1, its exact Lean commit, Mathlib commit, and dependency manifest; the JSON records those pins. No fresh dependency repository was accessed.

For a normal proof PR, the current workflow permits exactly one added proof/reduction/statement file, or a shorter existing proof, and no other change. It runs the unchanged lint and official checker, restores its trusted main cache without saving a PR cache, and ends successfully only if `verdict.json` says `accepted`. The workflow's actions and installer behavior are the existing repository contract; this review does not claim every action/installer is content-pinned.

## Duplicate checks and their limit

The canonical branch is `math-fleet/proof/3a32c461f7152479a3607416aa9898ff9b78e299e90e98e70e31906f631f98a0`. Its ref lookup returned 404; the all-state canonical-head PR lookup returned no PRs; the exact-target PR search returned zero results with `incomplete_results=false`; the additional open-PR search for `R47.H1` also returned no results.

The exact proof path is `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean`. Its immutable subtree `2f7d6757f731cb46c69d8e36ec63e634311c499c` was unavailable on two bounded reads. **The owner must close that exact path check before creating the clean publication branch.** Search results alone do not establish file absence, and ref/PR state can race after this snapshot.

## Accepted source stays separately bound

The existing [accepted native run](https://github.com/tharunekam/open-math-agents/actions/runs/46390774112) applies to source `449ed3ebf58eaf5707718023031939a2887cfb79`, proof SHA256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`, and verification key `1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff`. Its frozen receipt is unchanged. A clean publication head must receive its own required current repository check; the source-449 receipt must not be relabeled as that head's acceptance.

No source edits, remote writes, lease changes, PR creation, artifact download, compiler invocation, or unrelated project access were performed. Current main evidence is anchored at [commit 86dc546371dc9a41ca4c4f7bc791dcef991ba2d9](https://github.com/tharunekam/open-math-agents/commit/86dc546371dc9a41ca4c4f7bc791dcef991ba2d9).
