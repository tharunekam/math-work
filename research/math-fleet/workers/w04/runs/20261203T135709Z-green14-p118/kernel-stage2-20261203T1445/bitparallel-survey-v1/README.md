# Eight-residual survey of the p = 118 search

Both native schedules closed all eight selected residuals. They chose the same split points and produced the same per-residual breadth-first transcripts. The independent native planner reproduced all eight split totals. The pooled schedule processed 45,060 partial assignments in 25 batches, split 22,526 of them, and closed the other 22,534 by contradiction. These are exhaustive results for the eight selected roots. No complete 924-residual board check or new Lean run was performed.

## Selection and work distribution

The 924 archived residuals were sorted by the original search's node count and leaf ID, then divided into eight nearly equal strata. We chose the minimum in the first stratum, the upper median of the whole population in the fifth, the maximum in the last, and midpoint ranks elsewhere. That preserves the two earlier probes and includes both extremes. We did not select on the improved search results.

| Leaf | Original nodes | Split lanes | Terminal lanes | Separate batches | Sweeps | Peak live batch | Branch points, raw bytes | Branch points, XZ bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1146 | 2,170 | 111 | 112 | 13 | 58 | 38 | 111 | 172 |
| 1047 | 23,715 | 2,196 | 2,197 | 20 | 95 | 746 | 2,196 | 1,944 |
| 122 | 31,777 | 3,924 | 3,925 | 20 | 103 | 1,264 | 3,924 | 3,612 |
| 498 | 39,998 | 693 | 694 | 18 | 77 | 194 | 693 | 732 |
| 1152 | 44,956 | 737 | 738 | 18 | 88 | 214 | 737 | 752 |
| 1051 | 58,468 | 3,635 | 3,636 | 24 | 120 | 1,000 | 3,635 | 3,028 |
| 731 | 66,057 | 444 | 445 | 16 | 72 | 128 | 444 | 500 |
| 1343 | 79,249 | 10,786 | 10,787 | 25 | 133 | 3,002 | 10,786 | 9,572 |

Seven stored split choices per root supply the initial plan. Beyond that prefix, the algorithm chooses the highest unknown point in the first shortest remaining progression. The number of branches varies substantially even between residuals of similar original cost. Each surviving lane gained two child states, one red and one blue at a previously unknown point. Every residual finished with an empty queue, with one more contradiction than split.

## Pooled execution and coverage

The batch width limit was 8,192. A partially occupied batch uses only its actual number of lanes in the integer encoding. Pooling all eight roots reached 5,644 lanes in the widest batch. Average occupancy relative to a fixed 8,192-slot capacity was 22.0%. The pooled execution needed 155 propagation sweeps, or 348,816 individual lane-sweeps. The independent point-array implementation checked all output masks in a heterogeneous depth-seven batch of 738 distinct states from all eight roots. Both implementations took seven sweeps and agreed on every red and blue bit for all 614 surviving lanes. Each individual run additionally checked a heterogeneous batch against that independent implementation.

| Pooled native CPU category | Seconds |
|---|---:|
| Propagate packed progressions | 1.860 |
| Transpose input states into color planes | 1.181 |
| Pack planes into two integers | 0.077 |
| Unpack output integers into planes | 0.047 |
| Extract each surviving child state | 1.241 |
| Choose split points | 1.334 |
| Independent reference comparison | 0.098 |

The pooled run took 6.025 seconds of wall time. Native branch selection and state rearrangement together took more CPU than packed AP propagation. The existing widened Lean benchmark times propagation of a single repeated batch; it does not time these operations.

## Site budget and certificate size

Weighting each observed count by its actual stratum population gives an illustrative **2,607,800 splits**, **5,216,524 lane evaluations** and **36,379,670 lane-sweeps**. With 8,192 slots occupied and a 7.43-second six-sweep Lean cost, the count-only model gives 4,731 seconds. Scaling the observed per-leaf lane-sweeps instead gives 5,499 seconds. Both exceed the 1,800-second candidate limit before accounting for new proof assembly, imports or queue handling. The measurement is not a statistical bound. Even assigning zero cost to the whole highest stratum leaves an illustrative 1,356,624 splits from the other seven strata, above the roughly 992,000-split six-sweep budget.

The actual eight branch-point strings contain 22,526 bytes raw; compressing their concatenation gives 19,372 bytes with zlib level 9 or 19,412 bytes with XZ preset 6. Weighting separately compressed stratum samples gives about 2.18 MB with zlib or 2.35 MB with XZ, versus a 524,288-byte cap for the complete Lean source. The verified seven-point split prefix still needs only 6,468 raw bytes for 924 roots, but the backend must then compute all other splits. Explicitly storing every split does not address the current time and source shortfalls in this sample model.

The source pins and terminal messages for two generic Lean foundations were independently audited in `foundation-audit.json`. The checked window lemmas establish sound all-blue, at-most-one-missing, forced-color and expansion operations. The checked index lemmas establish lane-preserving shifts, valid anchor masks and progression index arithmetic. Neither set proves closure of a Green14 residual or the registered H2 statement.

## Reproduction and files

```sh
python3 -B select_states.py
python3 -B survey.py
python3 -B audit_foundations.py
python3 -B summarize.py
```

Use this directory beside the retained `bitparallel-v1` and `bitparallel-wide-v1` directories. The selection script also uses the pinned archived Lean source, its independent extractor, and its native planner. The eight state files preserve exact geometric sets, ancestry paths, planner inputs, fitted plans and native counts. Per-residual and pooled receipts record every batch, depth and measured CPU category. The `traces` directory retains branch-point bytes, packed one-bit topology and compressed branch-point data. The legacy transcript can be reconstructed by reading each topology bit in breadth-first order, emitting a terminal token for zero and a split token plus one branch-point byte for one. Digests for all three encodings are in the receipts. Timestamped receipts will vary across runs; selected states, counts, and search transcripts are deterministic.
