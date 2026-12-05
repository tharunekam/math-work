# A finite Sidon witness through dyadic horizon fourteen

The witness contains 16,385 strictly increasing natural marks, beginning at zero. Its maximum ratio $a_{2^k}/((k+1)4^k)$ for $0\le k\le14$ is 34593209/11534336, approximately 2.999150. It occurs at level 10. The final mark is 9,053,348,001. Thus the finite optimum at horizon fourteen is at most this ratio.

| Level | Rank | Mark | Exact floor of cap |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 2 |
| 1 | 2 | 3 | 23 |
| 2 | 4 | 12 | 143 |
| 3 | 8 | 65 | 767 |
| 4 | 16 | 289 | 3,838 |
| 5 | 32 | 1,571 | 18,426 |
| 6 | 64 | 84,449 | 85,991 |
| 7 | 128 | 384,470 | 393,104 |
| 8 | 256 | 1,732,287 | 1,768,970 |
| 9 | 512 | 7,257,090 | 7,862,092 |
| 10 | 1,024 | 34,593,209 | 34,593,209 |
| 11 | 2,048 | 150,767,680 | 150,952,184 |
| 12 | 4,096 | 575,398,878 | 654,126,133 |
| 13 | 8,192 | 2,056,395,633 | 2,817,774,114 |
| 14 | 16,384 | 9,053,348,001 | 12,076,174,778 |

## Construction

Fix an odd prime $p$, a primitive root $g$, and $M=p(p-1)$. The residue $c_i$ is characterized by $c_i=i$ modulo $p-1$ and $c_i=g^i$ modulo $p$. Transform these residues to $r_i=u c_i-s$ modulo $M$, with $u$ invertible. The parameter file records the horizon, $p,g,u,s$, the inclusive upper limit, and then the ordered list of exceptional marks.

The reproducer inserts the exceptional marks, scans periodic lifts of the $r_i$ in increasing order, and accepts at most one lift per residue. Each accepted mark preserves uniqueness of pair sums. Sorting the result and taking its first 16,385 marks determines the packet.

To test modular pair sums efficiently, undo the affine transformation on their sum. The two CRT components give $i+j$ modulo $p-1$ and $g^i+g^j$ modulo $p$. They determine both the product $g^{i+j}$ and the sum of the two field elements. Those elements form the unordered pair of roots of the associated quadratic. Precomputed square roots and discrete logarithms recover their indices. The supplementary collection of sums involving exceptional marks explicitly checks every remaining possible collision.

## Completing the coefficient-three cutoffs

For a current Sidon set $C$, adjoining a fresh mark $x$ is allowed exactly when $x+c$ avoids $C+C$ for each $c$ in $C$, and $2x$ also avoids $C+C$. The search enumerated the resulting forbidden candidate positions and then tested compatibility between the additions.

The starting tuple needed another 24 marks through the level-ten cap. With 1,001 marks protected, 11,629 single additions passed the check individually. A compatible selection of 24 and a reconstruction of the modular tail reduced the search to the level-eleven cutoff. At that stage, 2,034 marks were protected and 15 more were required. In the closed interval from 14,000,000 below that cutoff through the cutoff itself, 126 candidates were individually admissible. A compatible selection of 15 produced this tuple. The listed parameters already contain the selected exceptions, so reproduction requires no search.

## Independent exhaustive checks

The verifier reads the final marks directly and places them in residue buckets modulo 1,024. For each residue, it sorts every positive difference in that residue and rejects duplicates. A separate pass sorts every unordered sum including doubles. Every eligible pair belongs to exactly one bucket. The two passes cover 134,225,920 differences and 134,242,305 sums. Exact rational arithmetic independently checks each dyadic bound. All sum and difference arithmetic in this verifier uses 64-bit integers.

Run `python3 verify_packet.py` in this directory with Python 3 and a C++17 compiler. It recompiles the construction and independent verifier, reconstructs the marks, checks the exact counts and ranks, and compares the canonical JSON and receipt bytes. The oracle test can also be run by compiling `test_oracle.cpp` with C++17. It checks all modular sum inverses for five small primes and compares 437,500 mixed insertion decisions with direct exhaustive checking.

This witness gives a finite upper bound. The behavior for all horizons remains open.
