# Independent exhaustive upper check for n = 23 through 26

`exhaustive_prime.cpp` tests universal inclusion of the first `n` divisors in a matching to `W` consecutive integer slots. Run `g++ -O3 -std=c++20 exhaustive_prime.cpp -o verify-prime` and then `./verify-prime n W`. A zero exit means all residues passed. The open interval in Erdős 711 then has length `W+1`.

For these four cases the program removes the row for the prime 23. The remaining rows repeat with period `P = lcm({1,...,n} minus {23})`. Since no other row is a multiple of 23, the phase of the removed row is independent of these residues. For each base residue the program checks *all* phases. This is a different algorithm from searching minimal Hall-obstructing families.

First, it constructs an ordinary maximum matching for the fixed rows by augmenting paths. A failure at this stage rules out simultaneous matching at this base. Otherwise the algorithm marks every currently unused slot as exposable. Whenever some fixed row has an edge to an exposable slot, the row's presently matched slot is marked exposable too. Iterating this closure is equivalent to alternating reachability from a free slot. The fixed matching can leave a slot free if and only if it is marked: reversing a shortest alternating path produces a matching exposing the slot, and the symmetric difference with any alternative matching exposing a previously occupied slot supplies such a path. Consequently a new prime phase can be appended exactly when some corresponding multiple lies in the marked set. The code checks this by bit operations on the available slots. The bit width admits at most 63 slots; all four runs are within this limit.

To cover many consecutive residues at once, offsets from `m` through `m+b-1` have the `W-b+1` slots from `m+b` through `m+W` in common. If all prime phases can be matched to this common interval, each of the `b` original width-`W` windows is certified. Otherwise the residue block is split recursively. Singleton blocks test precisely the requested width. Disjoint initial blocks partition `[0,P)`. This optimization can only avoid tests after proving the stronger assertion on the shared interval.

| n | W | Base residues covered | Block tests | Singleton tests | Open-interval upper bound |
|---:|---:|---:|---:|---:|---:|
| 23 | 51 | 232792560 | 34428863 | 1664 | 52 |
| 24 | 51 | 232792560 | 38696751 | 7540 | 52 |
| 25 | 57 | 1163962800 | 109642595 | 2652 | 58 |
| 26 | 60 | 1163962800 | 91036623 | 0 | 61 |

The four `universal_*.txt` outputs record the complete base range and exit zero. The tested source SHA-256 is `a31979de739674c1b3a482a8da26f531c85895235094333d15e4d6373b67458e`. The C++ computation is not a Lean certificate. The matching lower bounds also have independent, small divisibility witnesses in the six-row classification.
