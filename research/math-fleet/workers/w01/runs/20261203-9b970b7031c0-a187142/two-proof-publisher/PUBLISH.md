# Isolated two-proof candidate

The bundle restores a real commit containing exactly the two proofs in the manifest. Its sole parent is canonical commit `23b319aa7cb0fa9f941803bea6081166e41a0c57`. The candidate head is `7d9086400c37993a5882781d3a1688810f19290d`. It has been built and fetched locally. The manifest records the accepted source-check receipts and the 107 identical checker, catalog, statement and reduction entries. No official checker execution has been claimed on this newly assembled Git head.

## Restore and verify

Run these commands in an OMA checkout with the canonical repository configured as `upstream`. Set `packet` to the local directory containing this document. The bundle supplies the candidate and uses its upstream parent as a prerequisite.

```sh
packet=/absolute/path/to/two-proof-publisher
if [ ! -f "$packet/two-proofs.bundle" ]; then
  python3 -c 'import base64,sys; sys.stdout.buffer.write(base64.decodebytes(sys.stdin.buffer.read()))' \
    < "$packet/two-proofs.bundle.b64" > "$packet/two-proofs.bundle"
fi
base=23b319aa7cb0fa9f941803bea6081166e41a0c57
candidate=7d9086400c37993a5882781d3a1688810f19290d
source_ref=refs/heads/oma/batch-w01-a187142-h1-a162657-h2-23b319aa
local_ref=refs/oma-incoming/w01-two-proofs-23b319aa
git cat-file -e "$base^{commit}" || git fetch --no-tags upstream "$base"
(cd "$packet" && printf '%s  %s\n' 988f6e105cd120e2edb4fd74f93ec18f4f215666ec75ad8ee2ecd3598172ffc0 two-proofs.bundle | shasum -a 256 --check)
git bundle verify "$packet/two-proofs.bundle"
git fetch --no-tags --no-write-fetch-head "$packet/two-proofs.bundle" "$source_ref:$local_ref"
test "$(git rev-parse "$local_ref")" = "$candidate"
test "$(git show -s --format=%P "$candidate")" = "$base"
git diff-tree -r --no-commit-id --no-renames --name-status "$base" "$candidate"
git show "$candidate:proofs/oeis-a162657.R1.H1.R1.H2.lean" | shasum -a 256
git show "$candidate:proofs/oeis-a187142.R1.H1.lean" | shasum -a 256
```

The expected diff is an addition for each of the two paths in `manifest.json`. The expected proof SHA-256 digests are `dca6ea9d74cb4567f65efcbd7ed4dd5336637604924b4496aedb4c9f39322417` and `9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e`, respectively. The supplied `verification/roundtrip.json` records a successful fetch and byte verification in a separate bare repository that had access only to the upstream base before import.

## Publication ownership and current evidence

The bundle ref is a local transport name. The prepared packet creates no fork ref, publisher marker, coordinator transition or upstream PR. Before any external write, appoint one isolated authenticated publisher for both exact targets under the existing fleet process. A direct worker's canonical `math-fleet/proof/<target hash>` intent and a scheduled publisher's shared multi-file queue have different head and branch semantics. The active w08 occupancy fix and its two recovery batches remain independently owned. A standalone operator must reconcile both targets, any existing handoff or intent, the intended remote ref and any existing canonical PR so there is a single publisher. The candidate can be restored independently of any publisher installation.

Immediately before submission, refresh current upstream main, both exact proof paths and their prerequisites, and each target's fleet and desk state. Verify all-author open batch changed-file occupancy as well as the per-path earliest index. A partial GitHub inventory or an empty individual-filing index alone cannot clear multi-file PR occupancy. If upstream main advanced, refresh the candidate and its verification bindings against the current base as required by the live fleet instructions. Recheck the precise candidate checkout with the unmodified official checker where an exact-head record is required.

Use the public PR body after the selected publisher has live authorization, branch and filing-order confirmation. It follows the handoff publisher's public no-lease table format; service tokens remain private. Preserve the immutable fork head, confirmed upstream PR URL, per-file checks and canonical merge evidence as they become observable. Reconcile every uncertain external write before retrying. [Fleet operating protocol](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md) · [Submission and handoff instructions](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md)
