# A finite Sidon witness through dyadic horizon fifteen

The witness contains 32,769 strictly increasing natural marks, beginning at zero. Its maximum ratio $a_{2^k}/((k+1)4^k)$ for $0\le k\le15$ is 217102093/50331648, approximately 4.313431. It occurs at level 11. The final mark is 43,823,513,357. Thus the finite optimum at horizon fifteen is at most this ratio.

| Level | Rank | Mark | Exact floor of cap |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 4 |
| 1 | 2 | 3 | 34 |
| 2 | 4 | 12 | 207 |
| 3 | 8 | 65 | 1,104 |
| 4 | 16 | 289 | 5,521 |
| 5 | 32 | 1,571 | 26,501 |
| 6 | 64 | 99,978 | 123,674 |
| 7 | 128 | 534,927 | 565,370 |
| 8 | 256 | 2,410,920 | 2,544,165 |
| 9 | 512 | 10,744,399 | 11,307,400 |
| 10 | 1,024 | 47,271,195 | 49,752,562 |
| 11 | 2,048 | 217,102,093 | 217,102,093 |
| 12 | 4,096 | 742,249,838 | 940,775,736 |
| 13 | 8,192 | 2,600,705,461 | 4,052,572,402 |
| 14 | 16,384 | 9,261,145,659 | 17,368,167,440 |
| 15 | 32,768 | 43,823,513,357 | 74,104,181,077 |

## Construction

Fix an odd prime $p$, a primitive root $g$, and $M=p(p-1)$. The residue $c_i$ is characterized by $c_i=i$ modulo $p-1$ and $c_i=g^i$ modulo $p$. Transform these residues to $r_i=u c_i-s$ modulo $M$, with $u$ invertible. The parameter file records the horizon, $p,g,u,s$, the inclusive upper limit, and then the ordered list of exceptional marks.

The reproducer inserts the exceptional marks, scans periodic lifts of the $r_i$ in increasing order, and accepts at most one lift per residue. Each accepted mark preserves uniqueness of pair sums. Sorting the result and taking its first 32,769 marks determines the packet.

To test modular pair sums efficiently, undo the affine transformation on their sum. The two CRT components give $i+j$ modulo $p-1$ and $g^i+g^j$ modulo $p$. They determine both the product $g^{i+j}$ and the sum of the two field elements. Those elements form the unordered pair of roots of the associated quadratic. Precomputed square roots and discrete logarithms recover their indices. The supplementary collection of sums involving exceptional marks explicitly checks every remaining possible collision.

## Independent exhaustive checks

The verifier reads the final marks directly and places them in residue buckets modulo 4,096. For each residue, it sorts every positive difference in that residue and rejects duplicates. A separate pass sorts every unordered sum including doubles. Every eligible pair belongs to exactly one bucket. The two passes cover 536,887,296 differences and 536,920,065 sums. Exact rational arithmetic independently checks each dyadic bound. All sum and difference arithmetic in this verifier uses 64-bit integers.

Run `python3 verify_packet.py` in this directory with Python 3 and a C++17 compiler. It recompiles the construction and independent verifier, reconstructs the marks, checks the exact counts and ranks, and compares the canonical JSON and receipt bytes. The oracle test can also be run by compiling `test_oracle.cpp` with C++17. It checks all modular sum inverses for five small primes and compares 437,500 mixed insertion decisions with direct exhaustive checking.

This witness gives a finite upper bound. The behavior for all horizons remains open.
