# A325480, width 36, seed 25

W9061626 generated the 23 local dictionaries and 71 packed offset certificates at math-work commit `09832ac96c2a434832747c8c992aa26eee8cfcbe`. Session `sess-20261208-2247-d20f94` independently recovered the 47 exact Lean sources and verified the 23 data modules against Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

Every original data module compiled with warnings as errors in a separate process. Every resulting object passed a separate `leanchecker -v` run. A further compiled and kernel-checked audit imported all 23 objects and printed the dependencies of every `allAuthentic` declaration. All 23 use exactly `propext` and `Quot.sound`. The dictionaries contain 824 rank fields, 7,613 normalization entries and 7,768 mask rows across the groups. Counts include entries reused in different groups.

`dictionary-receipt.json` retains each command, start time, runtime, maximum resident memory, exit, stdout, log hash, source hash, direct dependency hashes and object hash. Source and object hashes for the six original cofactor prerequisites are in `cofactor-receipts.json`. The source archive and group manifest are available at the original commit under `research/math-fleet/workers/w9061626/registered-offsets/local-dictionary/`.

## Reproduce the dictionary checks

Use the pinned Lean 4.33.1 Linux release and the following commands from this directory. The first argument to prepare.py is a math-work checkout containing the original worker commit. The output directory must be fresh. No Mathlib modules are required by the dictionary-only portion.

```sh
checkpoint_dir=$(pwd)
output_dir=$(mktemp -d)
python3 prepare.py /path/to/math-work "$output_dir" > "$output_dir/source-check.json"
cd "$output_dir/cofactors"
export LEAN_PATH="$output_dir/build:$output_dir/cofactors"
for suffix in Sound Phase Rows Evaluation Certificates Oracle; do
  module="Owner36Cofactor$suffix"
  lean --root=. -j1 -M2200 -DElab.async=false -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
  leanchecker -v "$module" || exit 1
done
cd "$checkpoint_dir"
python3 native.py "$output_dir" data --jobs 2
python3 audit.py "$output_dir" --data-only
python3 collect.py "$output_dir" "$output_dir/cofactors" --data-only > "$output_dir/receipt.json"
```

The 23 independent authentication theorems certify the local mathematical lookup tables. The 23 offset results and their assembly require the registered ancestor modules and separate kernel verification. The registered H2 requires ten seeds, 25–34.
