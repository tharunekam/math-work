# Generation 57: exhaustive two-coordinate CRT neighborhoods of kernel-checked exact-three seeds

This search uses the three earlier kernel-checked exact-three targets in STATE.json, retaining odd parity. Select every CRT class modulo the primorial through 37 that agrees with at least one seed at all but at most two odd-prime coordinates. Exhaustively verify all feasible lifts in [2000000000000001,2019999999999999]. This band is disjoint from the recorded major 91-progression/mitm and later plateau/targeted bands (the previous mitm stops at 1800000000000000 and the next high plateau starts at 3113727294629421). Isolated previous record-gap or structured scout overlap was not independently ruled out; no claim that every point is unprecedented. This covers the selected classes only, not all integers in the interval. Exact registered indices s>=2,t>=1 and odd prime p>=3; multiplicities retained.

The primary and audit paths derive from generation56 lower.cpp (0700a246a8d50f662cda6ceed1441d91486e97a1). They share the driver and modular multiplication, but independently construct their Fibonacci/Catalan inventories, CRT class sets, prime sieve and modular exponentiation schedules. Both preserve residual-equals-sieving-prime exceptions. Primary uses the seven deterministic uint64 Miller-Rabin bases; audit uses the first twelve prime bases (Sorenson–Webster, Math. Comp. 86 (2017), 985–1003, bound exceeds 2^64). The eight complete raw witness streams compare byte-for-byte. Third check audit.py independently enumerates exact classes by choosing the changed-coordinate subset (zero, one or two) with Python CRT inverses, compares the full expected ordered target sequence against every shard, regenerates indexed shift multiplicities, and checks each global minimizer by direct SymPy indexed enumeration. Its observed result.json is archived byte-for-byte; runtime seconds are naturally variable on replay.

Reproduce:
    g++ -O3 -std=c++20 -Wall -Wextra two_neighbors.cpp -o two_neighbors
    for mode in primary audit; do
      for i in 0 1 2 3 4 5 6 7; do
        /usr/bin/time -p -o $mode-$i.time ./two_neighbors $mode $i >$mode-$i.log
      done
    done
    for i in 0 1 2 3 4 5 6 7; do cmp primary-$i.tsv audit-$i.tsv; done
    python3 audit.py

All commands completed successfully, no incomplete run used. 44823 classes; 120769 targets; 10175853 residual tests per mode; 3584162 distinct prime summand occurrences; 3595315 indexed triples. Both exact minima 9, four indexed minimizers, no zero. This does not improve the global exact-three minimum. Raw 42121326-byte streams per mode are not uploaded; exact hashes, source and replay instructions are recorded. No Lean proof, full conjecture or counterexample.
