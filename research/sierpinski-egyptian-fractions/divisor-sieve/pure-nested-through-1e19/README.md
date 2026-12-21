# Positive first-branch nested witnesses through 10¹⁹

For each integer `1 < p ≤ 10^19` with `p = 278460k + 1` passing all 25 original Sierpiński R2.H2 prime masks, this computation found positive natural numbers `s,d` with `d | sp+1` and `5s | d+1`. Every reported certificate is tested with arbitrary-precision integer arithmetic against both divisibilities. This is a computational result. The bound is inclusive and no primality or other divisor hypothesis is used.

The exact mask progression contains 13,736,975 inputs including one. The 250-by-250 parameter search certifies 13,673,238. Widening both parameters to 2,000 certifies 63,624 more. The last 112 nonunits have independent shifted-divisor certificates with offsets 4, 9, 14, 19, 24, 29 or 44. The unit is the unique exception. For p=1 every eligible divisor satisfies d≤s+1 and hence d+1<5s for positive s, excluding both branches.

The enumerator extracts the canonical 25 bit masks from Git blob `2150a04f5e8de94335121fa6b1e97b2f2e2515d3`. It builds a CRT wheel, visits every surviving congruence progression and checks the remaining masks. The first two stages construct d=5st−1 and verify d | sp+1 exactly. The final stage chooses q | (p+F)/5 with F | q+1, then sets s=(q+1)/F, v=(p+F)/(5q), d=5sv−1. It retests the original divisibilities directly. The per-shard digest signs sorted decimal k,s,d rows for the first two stages. The JSON stores every remaining shifted certificate explicitly.

Run from this directory with Node.js, C++17, Python 3, SymPy, Git and the upstream registered R2 source. The calculations can be resumed from a partial output directory. The committed report is the expected comparison.

```sh
cp /path/to/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean canonical.lean
test "$(git hash-object canonical.lean)" = 2150a04f5e8de94335121fa6b1e97b2f2e2515d3
g++ -O3 -std=c++17 wide-search.cpp -o wide-search
node run-pure.mjs 0 100
python3 shifted_fallback.py
python3 replay_report.py
cmp pure-nested-full.json expected.json
```

Expected report SHA-256 is `c5537d152adf93397b9fb63a21913700d64162e7963442a0594fd7bcbe3da7ed`.
