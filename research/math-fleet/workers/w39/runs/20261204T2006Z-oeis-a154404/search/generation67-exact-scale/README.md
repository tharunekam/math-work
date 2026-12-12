# Generation 67: next 2^24 consecutive exact counts

The previously archived interval ended at 50014294188032. This disjoint extension covers **50014294188033–50014310965248**, all 16,777,216 targets, using the unchanged generation 64 packed and direct exact sieves. Both enumerate the exact registered indices s >= 2, t >= 1 and odd primes. Each possible composite residual is removed by a prime no larger than its square root. The two full count streams agree byte for byte (SHA-256 in RECEIPT.json). A third program independently exhausts all indexed pairs at the unique minimum by trial division. Ten distinct representations, not a zero. No universal claim.

The claim was recovered by the existing read-only hosted original planner after local Git DNS failure; the proposal hash was checked, the exact proposal staged, and the registry updated using expected-head CAS. No planner changes or permissions changes.

## Reproduction

Copy `../generation64-packed-count/packed.cpp` and `direct.cpp` to a scratch directory; check source hashes in receipt. Compile each with `g++ -O3 -Wall -Wextra -std=c++17`. Execute `packed 50014294188033 16777216` in a packed output directory. Execute `direct START 4194304` in each of four separate output directories for START=50014294188033,50014298382337,50014302576641,50014306770945. Concatenate the four direct.tsv in that order and compare with packed.tsv using cmp. Run `python3 audit_min.py` and compare audit_min.log. Actual wrapper timed out after the five successful executable exits and initial comparison; comparison and hashes were rerun as a separate successful command. Timings from original per-program /usr/bin/time -v logs are in the receipt. No raw streams uploaded.

## Original stdout from the five successful programs

```
interval 50014294188033 50014310965248 N 16777216 fib 66 cat 26 shifts 1706 pairs 1715 base_primes 481237 merged_groups 344 odd_cells 3290195717 packed_blocks 223608832 occurrences 910231298 indexed 915020968 min_distinct 10 min_indexed 10
min 50014310617285 10 10
interval 50014294188033 50014298382336 N 4194304 fib 66 cat 26 shifts 1706 base_primes 481237 shift_cells 3577741312 occurrences 227582214 indexed 228779504 min_distinct 13 min_indexed 13
min 50014296244567 13 13
interval 50014298382337 50014302576640 N 4194304 fib 66 cat 26 shifts 1706 base_primes 481237 shift_cells 3577741312 occurrences 227688831 indexed 228888896 min_distinct 13 min_indexed 13
min 50014299748837 13 13
min 50014302209663 13 13
interval 50014302576641 50014306770944 N 4194304 fib 66 cat 26 shifts 1706 base_primes 481237 shift_cells 3577741312 occurrences 227479813 indexed 228675827 min_distinct 13 min_indexed 13
min 50014303053177 13 13
min 50014303211413 13 13
interval 50014306770945 50014310965248 N 4194304 fib 66 cat 26 shifts 1706 base_primes 481237 shift_cells 3577741312 occurrences 227480440 indexed 228676741 min_distinct 10 min_indexed 10
min 50014310617285 10 10
```

The next untouched consecutive integer is 50014310965249. No original-target solution is asserted.
