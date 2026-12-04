# Completed inverse-anchor rectangle

All 9,840 rows for 161≤b≤10,000 completed with zero process exit and an exact no-gap row-set assertion. This covers **528,484,665** ordered triples (1,b,c), b<c≤10^12, for which x=1 is a positive integer square input. For each triple the inverse sieve exhausts all1≤x≤10^6. It generates21,085,128,542 (b,c,x) candidates and77,761 additional anchor matches.

Exactly three coefficient triples have at least four inputs in the rectangle; each has exactly four. None has five or six.

| Triple | All inputs through10^6 |
| --- | --- |
| (1,161,1680) | 1,3,17,120 |
| (1,809,2419) | 1,5,623,831 |
| (1,840,305761) | 1,34,363,6347 |

The first curve was already checked through10^100 in prior W10 commit aa63b65fe2579c26cdb73e82bf9f996fa43163e1, variable-anchor/paired-slope-deformations/. The second was already checked through10^80 in commit9d5189ed44b9f253aad8357b15bcaef7de, checkpoint-0546/elliptic-search/767-bounded-crosscheck.json.gz; its separate remaining interval through10^100 was completed now. The third was not present in the compared prior curve tables; its complete bounded Pell check through10^100 also gives exactly these four inputs. Exact receipts and provenance are at292e44da6fd3e133b37131f9909d251e1f06cdfb, research/math-fleet/workers/w10/runs/20261204T2055Z-inverse-anchor-followup/. A new radius≤3 group-point pool for the third curve, normalized at all rational origins in all four branch charts, found no six-clique; source/receipt358bd448a6d533abc9c721df3aa2a2374cbd2d27 in that same directory. Do not repeat those curve checks.

## Reproduction and scope

Source: inverse_anchor.cpp, SHA-256 473a6fa74d89795269ec020c01071ad233aea9c3ddb15e452c2a428e992244ab, compiled with g++ -O3 -std=c++20 -fopenmp. The command partitions were (X,b_min,b_max,c_max,threads)=(1000000,161,176,1000000000000,4), then177..512, then513..10000. All three command sessions exited0. Internal controls checked280 small models by direct integer square tests and recovered the five known inputs for(1,2,53). An independent subagent audited the squarefree/CRT proof and completion rows, then checked the extension's integer overflow bounds through b=10000.

all-rows-161-10000.jsonl.gz contains every exact per-b row in increasing b order. Its compressed SHA-256 is 7e9b049b75da7d7ed47dbbcef633047b4fffbaddfa6a216ef9171c0d4f594727; decompressed SHA-256 9b3cc92b2a93b89adcc30530659b765a16fedcfe770aa7b0124121c05b469458. The summary records byte counts and Git object identity. Use Python gzip to recover the JSONL; no approximate arithmetic determines a verdict.

The final product bound is below1.01·10^34, well within unsigned128-bit arithmetic. Every approximate square-root seed is corrected by exact integer comparisons. Counts saturate at6 intentionally; no row reaches5, so no count information relevant to the target is lost.

This is a complete finite census in its explicitly restricted domain, **not a solution of MO511399**. It does not cover a≠1, triples lacking x=1, coefficients beyond these ranges, or inputs beyond10^6 except for the three separately checked curves. There is no new Lean file, official root-checker acceptance, or upstream submission from this search.

For any future disjoint search, retain three-input models as well as four-input models before discarding counters; it permits targeted followup without repeating a completed rectangle.
