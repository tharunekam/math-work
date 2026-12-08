# Vega16 heavy-core certificate checkpoint

The exact claimed step is `Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2`. On the ten-vertex support graph 735071281600, the 970 individually checked simplices from the previous ledger and the 21 further archived Lean receipts cover 991 of the original 1,006 full-dimensional simplices. The 21 receipts predate this checkpoint. This audit joins the receipts to their ordered vertex coordinates in the original mesh. Root 617 compiled and fresh-imported successfully. Its job later failed in a separate support adapter.

The remaining 15 simplex indices are 204, 205, 281, 289, 313, 332, 516, 531, 542, 547, 604, 642, 644, 648 and 685. A separately staged finite-geometric coverage proof is under verification at source `376dc5f7d10f9d7cdb8e7e48f3d3ce55ee921a01` and workflow commit `43b14051ad9b0f05c96dfb98284f47549b534bf9`. The exact 16-vertex theorem remains open.

## Reproduce the receipt audit

Work from this branch. The 970-root ledger and both geometry files were already committed at `5fea72e026cb2478884322aa310bc4f8d81a6fcd`. The fourteen archives are GitHub Actions artifacts in `tharunekam/math-work`. The receipt lists their SHA-256 hashes and workflow run IDs in `artifacts.json`. The following commands require authenticated GitHub CLI access to those original archives.

```sh
worker=research/math-fleet/workers/w9061605/verification/ten-class
prior=research/math-fleet/workers/w160
archive_dir=$(mktemp -d)
for id in $(jq -r '.[].id' "$worker/artifacts.json"); do
  gh api "repos/tharunekam/math-work/actions/artifacts/$id/zip" > "$archive_dir/$id.zip"
done
python3 "$worker/audit_native.py" "$archive_dir" "$prior/vega16/ten" \
  "$prior/verification/original-native-47639742380/group-0/native-970.json" \
  "$worker/artifacts.json" "$archive_dir/replay.json"
cmp "$archive_dir/replay.json" "$worker/native-991.json"
```
