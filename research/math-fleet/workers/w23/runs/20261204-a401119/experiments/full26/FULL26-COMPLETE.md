# Complete finite computation at n = 26

**Result:** among the 44,717,400 unit exponents modulo 2^26 - 1, exactly 650 have ordinary differential uniformity four. Their 25 Frobenius orbits are listed in `full26-positive-reps.tsv`. Thus the computed sequence value is a(26)=25, agreeing with 2 phi(13)+1.

This is a reproducible finite arithmetic computation in two explicit models of GF(2^26). It is not a Lean proof of the canonical theorem, an all-even-dimension result, or a publication-ready upstream root submission. No claim of first publication is made.

## Coverage

| Stage | Classes modulo Frobenius and inversion | Raw unit exponents |
|---|---:|---:|
| Excluded by restriction to GF(2^13) | not needed | 42,658,980 |
| Excluded by archived norm-family witnesses, after restriction | 187 | 9,724 |
| Excluded by archived sparse witnesses, after earlier filters | 27 | 1,404 |
| Excluded by eight new residual search shards | 39,359 | 2,046,642 |
| Positive: full normalized derivative census in both models | 13 | 650 |
| Total | 39,586 after subfield restriction | 44,717,400 |

The exact integer factorization is 2^26-1 = 3*2731*8191. Every unit exponent restricts to a unit h modulo 8191 on the subfield. For 7,813 different h there is an explicit collision with six distinct inputs; the remaining 377 residues are carried forward. Each h lifts to 5,460 unit exponents by the Chinese remainder theorem. The retained 2,058,420 exponents form 79,170 Frobenius orbits, or 39,586 classes when grouped also by inversion.

For a unit exponent, every Frobenius orbit has size 26, because a smaller positive doubling period would force 2^26-1 to divide a smaller 2^k-1. Inversion preserves the differential spectrum, but it is not part of the problem's orbit definition. There are two Frobenius orbits in the retained inventory that are fixed by inversion: representatives 13,981,013 (rejected) and 33,554,431 (positive). Thus the 13 surviving inversion classes represent 25 actual Frobenius orbits. The direct positive scan checks all 25.

The subfield, norm, and sparse archives originally use the tower model GF(2^13)[u]/(u^2+u+1), with base polynomial X^13+X^4+X^3+X+1. The explicit field bridge evaluates the two source generators at 13,001,019 and 33,640,894 in the field with primitive polynomial integer 67,108,935. Its 26 basis images have binary rank 26. It replays all 8,187 norm witnesses and 27 sparse witnesses, plus all 7,813 subfield rejections again at their actual residue exponent, in the new basis.

For every residual negative class, its TSV gives b and x,y,z such that x,x+1,y,y+1,z,z+1 are distinct and all three derivative pairs have output b. Sampling is used only to find these points. The independent verifier recomputes the six full powers from the recorded points. Its aggregate replay checks all 39,359 rows, exact pinned exponents, shard disjointness and complete coverage. No unresolved or unprocessed row remains.

## Positive checks

For each of the 25 representatives, both full censuses iterate all 33,554,432 input pairs {x,x+1}, including {0,1}, and count all 67,108,864 outputs. For nonzero a, scaling x=a*y identifies the derivative with input difference a and output b with the increment-one derivative at output b/a^d. Hence the increment-one maximum gives ordinary differential uniformity for power functions.

The primary census uses discrete-log powers in the polynomial model 67,108,935. The independent census uses the reciprocal primitive polynomial 118,489,089, does not use the primary logarithm table, and builds the full power map by a multiplicative recurrence. Separate Python long-product arithmetic checks the four-input witnesses in each basis, while the complete spectra agree for all 25 actual exponents. In total, the two censuses evaluated 1,677,721,600 input pairs.

| Representatives | Zero-preimage outputs | Two-preimage outputs | Four-preimage outputs |
|---|---:|---:|---:|
| 24 Gold/Kasami or inverse representatives | 50,331,648 | 0 | 16,777,216 |
| Inverse orbit, represented by 33,554,431 | 33,554,433 | 33,554,430 | 1 |

## Replay

Start in `research/math-fleet/workers/w23/runs/20261204-a401119/experiments/full26/` on the w23 research branch. The exact Git blob pins for every prerequisite, binary-field model, complete-scan result and individual shard receipt are in `full26-complete-coverage.json` (blob `1ef3bdec3cf09d352d8f2331d0613bc5be8d1866`). The original norm archive was introduced by `9786edbae635c4aad093e0ec3befca1d6bf066cc`; the sparse archive by `ee015731ca83cb0e1468830a31f829bb34b67860`. Commit `fd215b505b9daa774149ad04cd6b03854ac28ffc` contains the complete negative campaign and prepared positive sources.

```bash
# Confirm the upstream mathematical target separately at the pinned upstream commit
# 1628738516e1604b29f22905af0a2a9a092fb75c, statements/oeis-a401119.lean.

# Rebuild the prior finite evidence from its self-contained sources when desired.
node ../norm26-research.cjs > reproduced-norm26.json
node ../sparse26-weight4-research.cjs > reproduced-sparse26.json
cmp reproduced-norm26.json ../norm26-results.json
cmp reproduced-sparse26.json ../sparse26-weight4-results.json

# Replay all archived tower-model witnesses inside the residual polynomial model.
node full26-field-bridge.cjs ../norm26-results.json ../sparse26-weight4-results.json > reproduced-bridge.json
cmp reproduced-bridge.json full26-field-bridge.json

# Regenerate exactly the candidate list and summary.
mkdir -p reproduced-inventory
node full26-inventory.cjs ../norm26-results.json ../sparse26-weight4-results.json reproduced-inventory
cmp reproduced-inventory/full26-candidates.txt full26-candidates.txt
cmp reproduced-inventory/full26-inventory.json full26-inventory.json

# Verify all immutable negative TSVs; this is sufficient without rerunning a search.
python3 full26-verify.py full26-candidates.txt full26-shard-{0,1,2,3,4,5,6,7}.tsv

# Recompute both full positive censuses sequentially; the negative C++ source is included.
g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra -Werror -pedantic full26-positives.cpp -o full26-positives
python3 full26-measure.py primary all 240 300 reproduced-primary.tsv reproduced-primary-time.json
python3 full26-measure.py independent all 240 300 reproduced-independent.tsv reproduced-independent-time.json
python3 full26-positive-compare.py full26-positive-reps.tsv all reproduced-primary.tsv reproduced-independent.tsv > reproduced-positive-compare.json
```

The two recorded positive runs exited zero and used under 0.8 GiB RSS each, sequentially. Timing fields and timing-dependent whole-file hashes need not match on another machine; compare the complete per-exponent spectra and mathematical witness checks. On a slower machine, increase the two explicit time bounds rather than interpreting a truncated run as complete. To check the existing archived positive outputs without recomputation, run the same Python comparison on `full26-positive-primary-all.tsv` and `full26-positive-independent-all.tsv`.

The remaining formal obligation is substantial: connect the finite-field models and checked arithmetic to the canonical Lean definitions, and establish the conjectured answer for every other even n>=12. The single value n=26 cannot supply this universal step.
