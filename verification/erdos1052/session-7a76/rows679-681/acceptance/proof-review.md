# Independent actual proof review: original H3 rows 679 and 681

**Verdict: passed.** This review concerns the exact original finite-row theorem triples only. It does not assert completion of H3, passage of the stock checker, upstream publication, or merge. No Lean command was rerun.

Session: `sess-20261214-0603-7a76`. Reviewer: `/root/audit_swarm`.

The reviewed run is GitHub Actions `49238805693`, activated from commit `e2f17afae5c50e3c15ca161ec896f4b042f820d9`. Its immutable publication is `c078104af443e51520a42192ba05d2065e002842`. The complete archive independently matches 15,901,823 bytes, SHA256 `b7ae1aacac510c2e3cfb5ff0aab954b82ca5427a331db6a637d8f6fcd5433d81`, and Git blob `d735c77fef4a5622bf747eb1134b5273af46ac93`.

## Exact proof coverage

| Original row | Configuration | Encoded actions | Actual actions | Segments | Last fuel | Modules | Commands | Named axiom reports | Maximum pending states |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 679 | sixHoles, base 19477, table index 58 | 711 | 713 | 45 | 9 | 51 | 105 | 68 | 21 |
| 681 | ordinary, base 7177, table index 149 | 726 | 728 | 46 | 8 | 52 | 107 | 69 | 54 |

Both rows retain search exponent 53 and initial depth 55. Their original packed cutoff exponents remain 54 and 48 respectively. The terminal trace includes two implicit zero-code actions after each encoded instruction stream; the decoder is not stopped merely because the encoded word is exhausted.

## What was checked

The review reads only the authenticated archive. An independently implemented literal parser retains Python arbitrary-precision integers and compares every pending item's depth, optional state, lower bound, complete ordered tag list, numerator, denominator, and remaining code. All 46 plus 47 full cursor definitions match their trace data. Original packed instructions were independently expanded, action counts and histograms checked, and every residual code matched the exact power-of-nine suffix. Every nonfinal frontier remains nonempty; both final full cursors are exactly `([], 0)`. The final one-action probe's full endpoints, positive consumed fuel, intermediate nonempty frontiers, and remaining-code sequence agree.

The original source and full remaining-row manifest are pinned to commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56`. Every position, accepted, and closed theorem has precisely the original unparameterized type and the independently frozen literal contract. The entire residual definition retains the original filter, configuration, cached price table, cutoff and search exponent. All 91 segment theorems check the complete adjoining cursors with `decide +kernel`. Both final proofs use all residual links in order and close the actual empty frontier with zero remaining code.

The exact source inventories, byte counts, Git blobs and SHA256 hashes agree between generated sources, fresh canonical projects and before/after snapshot rechecks. Every canonical source was strictly compiled and independently replayed using the genuine pinned Lean 4.33.1 runtime, with the unchanged verifier. The actual commands retain `--trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`; each proof command retains a 300-second limit and 3500 MiB sampled RSS cap. All 212 commands exited zero, with empty stderr, clean compiler output, and matching native replay markers. Both raw named-axiom outputs exactly match their complete ordered target inventories and receipts. Every report uses only `propext`, `Classical.choice`, or `Quot.sound`, or no axioms. Runtime/source rechecks passed; stock-checker and upstream verdict fields remain null.

Peak sampled process-group RSS was 809,902,080 bytes for row 679 and 878,800,896 bytes for row 681. Longest command durations were approximately 11.011 and 10.606 seconds respectively. These are measurements from the authenticated actual run.

`review.py` implements this review; `review-result.json` records source, trace, manifest, receipt and command hashes plus exact counts. Full archive member indexes, object inventories and publication mirrors are the separate review assigned to `/root/lean_setup`; this report makes no completion claim for that separate audit.
