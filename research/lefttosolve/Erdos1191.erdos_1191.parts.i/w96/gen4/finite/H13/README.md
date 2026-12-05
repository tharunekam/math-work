# A finite Sidon witness through dyadic horizon thirteen

The witness contains 8,193 strictly increasing natural marks, beginning at zero. Its maximum ratio $a_{2^k}/((k+1)4^k)$ for $0\le k\le13$ is 331759/147456, approximately 2.249885. It occurs at level 8. The final mark is 1,501,721,978. Thus the finite optimum at horizon thirteen is at most this ratio.

| Level | Rank | Mark | Exact floor of cap |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 2 |
| 1 | 2 | 3 | 17 |
| 2 | 4 | 12 | 107 |
| 3 | 8 | 65 | 575 |
| 4 | 16 | 289 | 2,879 |
| 5 | 32 | 10,676 | 13,823 |
| 6 | 64 | 58,427 | 64,508 |
| 7 | 128 | 283,326 | 294,896 |
| 8 | 256 | 1,327,036 | 1,327,036 |
| 9 | 512 | 5,856,801 | 5,897,937 |
| 10 | 1,024 | 25,805,458 | 25,950,926 |
| 11 | 2,048 | 91,840,696 | 113,240,405 |
| 12 | 4,096 | 326,436,281 | 490,708,423 |
| 13 | 8,192 | 1,501,721,978 | 2,113,820,899 |

## Construction

Fix an odd prime $p$, a primitive root $g$, and $M=p(p-1)$. The residue $c_i$ is characterized by $c_i=i$ modulo $p-1$ and $c_i=g^i$ modulo $p$. Transform these residues to $r_i=u c_i-s$ modulo $M$, with $u$ invertible. The parameter file records the horizon, $p,g,u,s$, the inclusive upper limit, and then the ordered list of exceptional marks.

The reproducer inserts the exceptional marks, scans periodic lifts of the $r_i$ in increasing order, and accepts at most one lift per residue. Each accepted mark preserves uniqueness of pair sums. Sorting the result and taking its first 8,193 marks determines the packet.

To test modular pair sums efficiently, undo the affine transformation on their sum. The two CRT components give $i+j$ modulo $p-1$ and $g^i+g^j$ modulo $p$. They determine both the product $g^{i+j}$ and the sum of the two field elements. Those elements form the unordered pair of roots of the associated quadratic. Precomputed square roots and discrete logarithms recover their indices. The supplementary collection of sums involving exceptional marks explicitly checks every remaining possible collision.

## Independent exhaustive checks

The verifier reads the final marks directly and places them in residue buckets modulo 256. For each residue, it sorts every positive difference in that residue and rejects duplicates. A separate pass sorts every unordered sum including doubles. Every eligible pair belongs to exactly one bucket. The two passes cover 33,558,528 differences and 33,566,721 sums. Exact rational arithmetic independently checks each dyadic bound. All sum and difference arithmetic in this verifier uses 64-bit integers.

Run `python3 verify_packet.py` in this directory with Python 3 and a C++17 compiler. It recompiles the construction and independent verifier, reconstructs the marks, checks the exact counts and ranks, and compares the canonical JSON and receipt bytes. The oracle test can also be run by compiling `test_oracle.cpp` with C++17. It checks all modular sum inverses for five small primes and compares 437,500 mixed insertion decisions with direct exhaustive checking.

This witness gives a finite upper bound. The behavior for all horizons remains open.
