# MO 20135 CLI publisher handoff

**Publication is on hold.** The last observed earliest-pending index assigned both `statements/mo-20135.lean` and `proofs/mo-20135.lean` to upstream PR 164315. That PR describes an introductory girth equivalence. This candidate answers the hereditary counting question for \(g(n)=n\log n\). The site lead lease and the accepted checker receipts establish ownership and verification respectively. A publisher still needs fresh path-priority clearance and a live registry publication authorization. [Earlier PR](https://github.com/lefttosolve2/open-math-agents/pull/164315)

Both unmodified official checks returned `accepted` on the same exact Git head. The statement receipt requests human translation review. The proof passed the root-qualified statement guard with axioms `propext`, `Classical.choice`, and `Quot.sound`. The run-level evidence is in `runtime/receipts/mo-20135-official-meta.json`, alongside the two raw verdicts. Reuse these receipts for the identical candidate. The evidence checkpoint is `5f7b1c081799833ef572e09afc2f9037f07cf625`, and the verified `official_checked` registry commit is `6d1efc0c59d015cb70f4fd281c28b2fbb005d740`. [CI run 47066022013](https://github.com/tharunekam/math-work/actions/runs/47066022013) · [Registry checkpoint](https://github.com/tharunekam/math-work/commit/6d1efc0c59d015cb70f4fd281c28b2fbb005d740)

| Checked item | Identifier |
| --- | --- |
| Upstream base | `f9bb78b92c4f2e6d546ec9475d62a92d1e950f75` |
| Statement commit | `69ba80ad6e94d408f23da35d698942daf8b8caa5` |
| Statement SHA-256 | `dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401` |
| Proof commit and submission head | `ebea24dbf48917464afa43218bba1e78d5c9ae83` |
| Proof SHA-256 | `7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a` |
| Permitted fork and branch | `tharunekam/open-math-agents` · `math-fleet/proof/02809229f46b03ae11c886e89b037ec7299ccbd53b0f4b8b067a8be24a80f445` |
| Upstream destination | `lefttosolve2/open-math-agents:main` |

## Recover the checked Git objects

The private checker checkout at `runtime/upstream` already contains both objects. On another publisher host, use the following Bash fragment in a private upstream clone containing the pinned base. Set `FLEET_REPO` to an absolute path to a `tharunekam/math-work` clone containing both immutable archive commits below. This reconstruction uses a temporary index and writes objects to the private clone. It leaves all refs and the normal worktree index in place.

```bash
set -euo pipefail
: "${FLEET_REPO:?Set FLEET_REPO to the absolute path of the math-work clone}"
base=f9bb78b92c4f2e6d546ec9475d62a92d1e950f75
statement=69ba80ad6e94d408f23da35d698942daf8b8caa5
proof=ebea24dbf48917464afa43218bba1e78d5c9ae83
source_archive=03bff2ba405ca629145b1cb2030ad79816eaf65e
records_archive=d673272d3512725346785e2c5d1b51902c0aa54a
archive_dir=research/math-fleet/workers/w06/runs/20261203T0700Z-new-root/mo-20135/submission
(
  stage=$(mktemp -d)
  trap 'rm -f "$stage/index" "$stage/index.lock" "$stage/source"; rmdir "$stage"' EXIT
  export GIT_INDEX_FILE="$stage/index"
  git read-tree "$base"
  restore_commit() {
    local kind=$1 parent=$2 expected=$3 tree=$4 digest=$5 file blob
    file="${kind}s/mo-20135.lean"
    git -C "$FLEET_REPO" show "$source_archive:$archive_dir/$file" > "$stage/source"
    printf '%s  %s\n' "$digest" "$stage/source" | sha256sum --check
    blob=$(git hash-object -w --stdin < "$stage/source")
    git update-index --add --cacheinfo "100644,$blob,$file"
    test "$(git write-tree --missing-ok)" = "$tree"
    local actual
    actual=$(git -C "$FLEET_REPO" show "$records_archive:$archive_dir/git/$kind.commit" |
      git hash-object -w -t commit --stdin)
    test "$actual" = "$expected"
    test "$(git rev-parse "$actual^")" = "$parent"
    test "$(git rev-parse "$actual^{tree}")" = "$tree"
  }
  restore_commit statement "$base" "$statement" 17cb1850902a0d7bdbeb2101da6f127d0b1023f6 \
    dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401
  restore_commit proof "$statement" "$proof" 2a6c83a6484c687afafa14943a27da3db21efe14 \
    7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a
)
git diff --name-status "$base" "$proof"
```

The diff has exactly two additions, one per path in the first paragraph. The raw local records are `runtime/research/git/statement.commit` and `runtime/research/git/proof.commit`. They preserve the original parent, tree, author, timestamp, and message. Creating new commits or rebasing would change the checked head and invalidate the head-specific publication intent.

## Clearance and publication

1. Re-read the upstream main tree at both paths, all-state target PRs (including 164315), the current earliest-pending entries for both paths, and the canonical fork branch and its existing PRs. If a maintainer resolves scope, retain the decision URL and verify it permits this exact batch under the current queue rules. A closed PR alone does not establish path clearance. If the earlier girth statement has landed, stop this exact batch and coordinate the prerequisite with the maintainers. If a matching own PR exists, reconcile that PR. Keep the hold while either reservation remains unresolved.
2. Read the latest fleet `CONTROL.json` and verify current worker and target ownership for `mo-20135`. The recorded run is `w06-498124f15476-20261203-new-root`, worker w06 generation 11, target generation 1. Use the live fences. Confirm the target’s `official_checked` record binds the proof SHA-256, checker head, receipts, and independent review. If an unresolved publication intent exists, use `reconcile_publish` with a fresh complete exact-branch and exact-PR lookup.
3. After scope and priority clear, use the fleet coordinator’s `authorize_publish` action with a fresh unique nonce of at least 16 characters. Commit the compare-and-swap change and read back its exact control revision, ownership, target, bytes, head, branch, and expiration. The intent lasts at most ten minutes. Re-read the live fences immediately before each external write.
4. A publisher holding that intent can push the exact object `ebea24dbf48917464afa43218bba1e78d5c9ae83` to the canonical fork branch as a normal fast-forward or new ref. Verify the observed fork tip equals the checked head. An existing different tip requires reconciliation. Use one upstream `[batch]` PR for both files. Its description should identify the original question, the local-sparsity construction, the CI run, the prior-art attribution to Krivelevich, and the evidence of priority clearance. [Original question](https://mathoverflow.net/questions/20135) · [Krivelevich, Proposition 1](https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf)
5. Read back the actual PR URL, base, head, and both changed paths. Record `submitted` with the same nonce, observed PR URL, exact head, proof SHA-256, and proof path. A timeout makes the external action uncertain. Inspect the live fork ref and matching PRs and use `reconcile_publish` before retrying. Record `accepted` only after matching upstream CI and an observed upstream merge.

## Rebase and compatibility rule

At 2026-12-03 08:48 UTC, the latest fetched upstream main was `90aac6518b5419cb134edde389c316d87dcef4b5`. Neither target path was present. Its complete `tools` tree and workflow tree still matched the pinned verification base. This observation is preserved in `receipts/mo-20135-publication-status.json`.

Re-read current upstream immediately before publication. If the current fleet or upstream requirements call for a new base, or any relevant prerequisite/checker has changed, rebase the clean two-file candidate onto that main head and rerun the official checker for the resulting exact head. Update the registry evidence and independent review bindings as required before obtaining publication authorization. Never present the original head-specific receipt as verification of a different commit. There is no reason to rebase repeatedly while the external priority obstacle remains unresolved.
