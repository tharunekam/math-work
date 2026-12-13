# 67,108,864 newly checked consecutive integers

Generation 77. Exact original registered Fibonacci/Catalan index inventory, odd prime summands only. This is eight times the immediately preceding 8,388,608-target census. New inclusive interval 50,014,373,879,809 through 50,014,440,988,672, immediately after the g76 endpoint at aab3414747e1d12e7140d24656758e58e32a2878. Distinct prime residual count and indexed triple count are tracked separately, including all coincident shifts.

Two independent implementations from generation64-packed-count (source blobs and SHA-256 checked before compilation) give identical byte streams in the new interval. All targets have at least nine distinct prime summands and nine indexed representations. The unique global minimizer 50014378599549 has exactly nine by independent exhaustive trial division (audit.log), covering all 1,715 eligible indexed pairs and 1,706 distinct residuals. The summed distinct prime count is 3,639,427,457, indexed triple count 3,658,564,553. This does not improve the earlier record of three representations elsewhere and is not a universal argument.

## Reproduce

From this directory, copy packed.cpp and direct.cpp from ../generation64-packed-count and audit_min.py from ../generation74-exact-census. Verify hashes in RECEIPT.json before use. Compile and run in a scratch directory with sufficient disk space (approximately 2.8 GB for raw streams).

    g++ -O3 -std=c++20 -Wall -Wextra packed.cpp -o packed
    g++ -O3 -std=c++20 -Wall -Wextra direct.cpp -o direct
    BASE=$PWD
    LO=50014373879809
    for j in $(seq 0 3); do
      mkdir -p p$j
      (cd p$j && /usr/bin/time -f '%e %M' -o time "$BASE/packed" $((LO+j*16777216)) 16777216 > log && sha256sum packed.tsv > sha256)
    done
    for j in $(seq 0 31); do
      mkdir -p d$j
      (cd d$j && /usr/bin/time -f '%e %M' -o time "$BASE/direct" $((LO+j*2097152)) 2097152 > log && sha256sum direct.tsv > sha256)
    done
    for p in $(seq 0 3); do
      { for j in $(seq $((p*8)) $((p*8+7))); do cat d$j/direct.tsv; done; } | cmp - p$p/packed.tsv
    done
    { for j in $(seq 0 3); do cat p$j/packed.tsv; done; } | sha256sum
    { for j in $(seq 0 31); do cat d$j/direct.tsv; done; } | sha256sum
    python3 audit_min.py 50014378599549 9

Actual run used four parallel workers per batch, four 2^24 packed shards and 32 2^21 direct shards, separately timed. All comparisons and hashes match. shards.tsv gives exact ordered interval bounds, row counts, byte counts, SHA-256, runtime, RSS, independent count totals, minimum rows and raw log hashes; d stands for direct, p packed. Audit time was 2.26 s. No arithmetic result from the earlier interval was rerun. No counterexample found. No Lean root check was attempted. Continue the full target, not a separate finite submission.
