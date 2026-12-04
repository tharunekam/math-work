# Independent verification of the first-offset bridge

The result in `../algebra/ONE_SIDED_BRIDGE.md` covers every actual bit length of the first odd offset. It assumes the stated corridor bounds at predecessor heights 3, 4, 5, 6 and all heights at least 7. I checked the proof and independently implemented the finite recurrence without importing the authors' transition, pruning, or capacity code. The outstanding finite corridor startup remains a separate premise.

## Anchors, length and room

Write $A=B+uQ$, $L=\operatorname{bitlength}(u)$, $U=2^L$. Then $UQ\le B$. Along an accepted carry path, the leading ordinary digit is either positive or zero. Every negative digit has position strictly below $L-1$, so $N<U/2\le u$. Telescoping gives $P-N=u$, including the terminal power $U$ on the positive side when present. The common payment total therefore satisfies $T=A+NQ<2A-B$. Every descending prefix payment starts at least at $B$ and finishes no later than $T$. It has strictly more than one full unit $B$ of unused room.

The negative candidate contains $A$. The positive one uses $B$ and binary coins, or the single anchor $2B$ and binary coins. These candidates are distinct in every case. When the terminal power is present and $UQ=B$, the positive anchor is $2B$ if available and the two copies $B+B$ otherwise. If $UQ<B$, then $2UQ\le B$. If $B+UQ$ were a denomination, rank-step applied to the single coin $B$ and the missing digit $UQ$ would force a full ray of rank at most one. Thus $B+UQ$ has the optimal two-coin anchor $\{B,UQ\}$ in this case. Charge the extra positive unit even when a separate denomination $2B$ exists. If the terminal power is absent, the positive anchor has just one coin $B$.

Let $t$ be the number of ordinary digits on the protected side seen **through** the currently tested digit. The preceding optimum has rank $t$ for a single anchor and $t+1$ for a double anchor. The one-unit surcharge in the positive unmerged case is exactly this extra unit. It also correctly adjusts the final comparison of the two full cardinalities. An accepted score at least zero means that full protection would yield a shortest candidate with a distinct competitor of at most the same cardinality. Consequently some protected prefix must fail, or its already optimal anchor gives an immediate contradiction. The guard at a failed digit supplies both the physical dimension for the corridor and the chain of powers through $2^h$ times that digit. The true dimension is at least $L-e$ for exponent $e$ because $UQ\le B$.

## Independent universal replay

For each protected sign and boundary carry I stored, at each spare threshold $0,\ldots,4$, the largest certified score among paths with at least that spare. The representation consists of 20 small integers. This differs from the original bitset of all pairs of spare and score. Both the stored spare and stored score are lower bounds on the actual path. Adding the deterministic capacity increment and subtracting the next use preserves the spare inequality. Adding the signed score increment preserves the score inequality. Clipping above 4 or 7 only reduces those bounds. Dropping scores below $-7$ can discard paths. Thus every accepted profile entry has a genuine witness satisfying every protected prefix guard and the final comparison.

The universal quantifier applies to input words, and each word needs one witness. If one prefix profile contains another, every continuation available to the smaller profile can also be taken from the larger profile. Keeping coordinatewise-minimal profiles therefore suffices. The implementation tests an odd final bit for every retained profile and propagates both possible bits. The one-bit input passes directly. The capacity increments are three-periodic at the depths where a repeated layer is used. Equal collections of minimal profiles at equal phases have identical futures, which proves coverage of all later widths.

The command `python3 audit_first_bridge.py` produced the following exact results.

| Terminal upper coin | Earlier depth | Repeated depth | Peak minimal profiles |
|---|---:|---:|---:|
| Extra term charged | 71 | 74 | 141 |
| Merged into the coin $2B$ | 68 | 71 | 176 |

The independent checker SHA-256 is `e119b77940131c8b44f9ff8183b48dc80816f6638929d579834a6dada5cb600e`. The reviewed original proof SHA-256 is `40a24778988bc81732449d12e5ee505c3b8a3858b5a5703b8ae0326092a539fc`.
