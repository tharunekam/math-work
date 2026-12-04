# Dimension 32: one Frobenius orbit

At n=32 the only unit-exponent Frobenius orbit whose power permutation has differential uniformity four is ordinary inversion. This is a finite computational upper bound supplemented by the independent ordinary-inverse theorem for even degree. Neither the upper bound at dimension 32 nor the universal OEIS conjecture is certified by this finite run in Lean.

## Exact coverage

For M=2^32−1, the 2,147,483,648 unit exponents divide into the following three disjoint sets (exponents modulo M, not already identified under inversion).

| Reason | Raw exponents | Evidence |
|---|---:|---|
| Restriction to GF(2^16) has differential multiplicity at least six | 2,146,435,072 | 32,752 bad base residues; six full powers replayed separately at every such residue |
| Restriction is an inverse rotation, but six full GF(2^32) inputs collide | 1,048,544 | all 16,384 nonstandard slope classes, including the nonstandard class {±256} fixed by inversion up to Frobenius |
| Ordinary-inverse Frobenius orbit | 32 | d=4,294,967,294, orbit minimum 2,147,483,647; the even-degree inverse has differential uniformity four |

The second row represents 32,767 original Frobenius orbits, not 16,384. Function inversion is used to transfer negative witnesses only. No positive classes are identified under inversion in the count. The canonical all-d statement is statements/oeis-a401119.lean blob 31bd532a378d07d1900cf213d0fac125832db78f at upstream commit 1628738516e1604b29f22905af0a2a9a092fb75c.

## Replay

Use Node.js, Python 3 and C++17; all source and receipt git blobs are listed in full32-aggregate.json. The inventory runner reads no network data and generates the exact base witness data and slope inventory. The second script invokes a bounded search executable; the third independently checks six genuine full-field inputs per negative. Use a fresh output directory for new timings; computed mathematical rows should agree, but measured times need not match the originals.

    node full32-inventory.cjs .
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic full32-slice.cpp -o full32-slice
    for i in 0 1 2 3; do
        python3 full32-measure.py shard 4 "$i" 90 "full32-shard$i"
        timeout --signal=KILL 120s python3 full32-verify.py full32-slopes.tsv "full32-shard$i.tsv" "full32-shard$i-replay.json"
    done
    python3 full32-aggregate.py

Use at most two processes in parallel. The aggregate checks per-file git object identity, raw-to-replay SHA-256, all 16,384 indices without overlap or gaps, normalized exponent, independently reconstructed CRT and modular inverse/Frobenius decomposition, collision spectrum, and full coverage of all original exponent units. No proper subfield other than GF(2^16) is needed.

The field is GF(2^16) with binary polynomial 65581, extended by u²+u+2048. Packed layers use 16 bits apiece. The norm-one generator is 396498851. Instead of a 4-billion-entry field table, the scan uses the complete 65,537-element circle and the 32,768 trace-one input pairs. See FULL32-TRACE-ONE-REDUCTION.md for the parameterization and exceptional output b=1, exact mathematical scope, and separate preliminary 128-slope benchmark.

All four disjoint shards finished within 0.35 s each, with peak search RSS at most 6,200 KiB. The independent replay took 7.15–8.19 s per shard and confirmed all 98,304 witness powers. Across 8,470,124 traced pairs, each nonstandard candidate had its first collision after 3 to 1,933 pairs (median 486). Of these first witnesses, 68 used three trace-one pairs, 16,261 used one base plus two trace-one pairs, and 55 used two base plus a trace-one pair (all at b=1). The JSON preserves exact step histogram, exceptional slopes, longest 16 and shortest 8, complete per-shard provenance, and empty unresolved/unprocessed lists. The longest row, slope 8809 at exponent 288616139, yielded output 5865 after 1,933 pairs.

Each negative certificate can be checked directly without trusting a statistical estimate, the speed of the lookup code, or an extrapolation from sampled values. For each row the three supplied even integers x identify six inputs x and x XOR 1; ordinary full tower powering verifies the same output at all three pairs. For an independent lower-bound check, ordinary inversion has two pairs at b=1, namely {0,1} and the two roots of x²+x+1, while every nonzero output b other than 1 has at most the two roots solving x²+x=1/b. Scaling handles arbitrary nonzero increments. This argument accounts for the special boundary and yields differential uniformity exactly four in every even binary degree.
