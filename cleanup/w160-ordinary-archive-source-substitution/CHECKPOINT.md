# Reproducible sources for all 991 ordinary Vega16 ten-class cells

The original build index identifies a single-file proof for each of 19 cells whose successful native Lean check used a split implementation. The affected cells are 47, 99, 123, 133, 134, 148, 150, 152, 154, 155, 295, 338, 417, 426, 507, 508, 512, 513 and 617. Cell 152 was already in the 970-cell ledger. The three conic declarations among the later 21 receipts match the original index directly.

The recovery program constructs a single source directory with all 991 ordinary root declarations and their dependencies. It stages the exact 19 replacement modules and all 932 private slices from 12 authenticated original archives. For each of the 951 staged modules it checks the original Lean command, its successful exit, empty compiler diagnostics, source bytes and compiled object digest. Each root passed a fresh import with the standard three axioms. All 12 archives contain byte-identical compiled copies of the five shared dependencies. The largest replacement module or slice is 73,689 bytes.

The completed source tree contains 2,145 modules and 42,749,817 bytes. The original endpoint checker ran on this tree and verified all 9,910 packed vertex equalities at the 991 exported declarations. The build order includes eight common modules, all ordinary roots, and all auxiliary modules. The complete root count remains 991. A combined Lean build of these sources, the separate geometric router for the remaining 15 cells, and the sixteen-vertex registered theorem each require their own result.

## Reproduce

Use Python 3.11 or later, Node.js and a checkout of `tharunekam/math-work` containing the history and files at `270eabbd23888ace436a420d13f48c1b3749b476`. That commit contains the pinned provenance, geometric inputs and the 991-cell audit. The command below uses GitHub CLI to retrieve the original archives named in the audit. The archives may also be supplied locally.

```bash
worker=research/math-fleet/workers
base="$worker/w160/verification/ordinary-991-provenance"
geometry="$worker/w160/vega16/ten"
audit="$worker/w9061605/verification/ten-class"
recovery=cleanup/w160-ordinary-archive-source-substitution
work=$(mktemp -d)
mkdir "$work/zips"

jq -r '.pins[].ref' "$base/origins.json" | sort -u |
  git fetch --no-tags --depth=1 --filter=blob:none origin --stdin
jq -r '.pins | keys[]' "$base/origins.json" |
  git fetch --no-tags --depth=1 --filter=blob:none origin --stdin
for id in $(jq -r '.[].id' "$audit/artifacts.json"); do
  gh api "repos/tharunekam/math-work/actions/artifacts/$id/zip" > "$work/zips/$id.zip"
done

node "$base/materialize.mjs" "$PWD" "$work/original"
node "$base/check-vertices.mjs" "$PWD" "$work/original"
python3 "$recovery/recover_split_sources.py" "$PWD" "$base" "$audit" "$geometry" \
  "$work/zips" "$work/original" "$work/ordinary"
cmp "$work/ordinary/receipt.json" "$recovery/receipt.json"
```

The resulting `sources/` directory contains all materialized Lean sources. `build-order.json` lists their dependency order. `source-hashes.json` covers the entire source tree. `module-hashes.json` gives the original archive, source digest and compiled object digest for every staged replacement module. The committed receipt binds these three generated files. The same 14 original archives also reproduced the owner's `native-991.json` byte for byte with its independent checker.
