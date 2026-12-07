# Conditioning the small seven-period core on the residue modulo 13

The regular part uses the 54-by-54 index quotient; the four additional characteristic primes are 13, 29, 211, and 421. For any surviving regular cell, each of the 49 lifts in the two seven coordinates has known Fibonacci residues at all four primes. Exactly 64 histograms suffice because the sixteen phase pairs and the two coordinate parities determine the lift distribution.

Fix the excluded residue modulo 13. Count all lifts that it hits. On the remaining lifts, for each of 29, 211 and 421 separately compute the largest possible excluded residue class. Their sum bounds the union on that complement. Maximizing over all thirteen choices gives an upper bound for the excluded union. This construction accounts for every overlap involving the modulus 13 in the initial union bound. The independent search over regular residues then uses these conditional histograms at every node. Primes outside the core keep the earlier tail bounds.

| Input parity | Guaranteed surviving lifts | Total admissible lifts | Visited search nodes | Improvement in surviving lifts |
|---|---:|---:|---:|---:|
| Even | 1,198,001 | 2,286,144 | 10,945 | 3,380 |
| Odd | 1,264,001 | 2,286,144 | 3,985 | 11,580 |

These improvements add $3380/2286144$ and $11580/2286144$ respectively to the rational lower bounds for mixed seven-period spectra, irrespective of how many higher-period characteristics participate. The source computes both lower bounds from their complete distributions. Run `node --max-old-space-size=256 check-seven-conditioned-core.mjs`.
