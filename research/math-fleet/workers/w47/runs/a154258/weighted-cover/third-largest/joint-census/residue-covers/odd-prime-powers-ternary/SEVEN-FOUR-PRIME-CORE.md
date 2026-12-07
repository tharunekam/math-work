# Jointly optimizing all four low seven-period residues

For each of the 64 possible regular-cell types, there are 49 lifts at the first seven-adic level. Every lift specifies a residue at each of 13, 29, 211 and 421. Fix the choices at the first two primes and count their union. On the complement, tabulate the separate columns and every pairwise intersection for 211 and 421. Their combined contribution is the sum of the two column counts less their intersection. Taking the maximum over all four residue choices gives the exact excluded count for any nonnegative weight vector of regular-cell types.

The branch-and-bound loop uses upper bounds obtained by omitting intersections. It discards a candidate only when that candidate cannot exceed an already attained union. An independent direct assignment enumerator agrees on all 64 unit vectors and on a three-class weighted vector, separately for each input parity.

The complete regular-row search gives 1,205,001 surviving even-input lifts among 2,286,144 and 1,268,501 odd-input lifts. It visits 2,417 even-input nodes and 2,350 odd-input nodes. Relative to the mod-13 conditioning previously used in the 603-digit-prime calculation, this adds precisely $7000/2286144$ on the even side and $4500/2286144$ on the odd side. Run `node --max-old-space-size=512 check-seven-four-prime-core.mjs` for a complete replay.
