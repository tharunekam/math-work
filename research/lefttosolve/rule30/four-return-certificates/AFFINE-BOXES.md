# Affine boxes of first-wrap agreements

Let $G$ be the set of positive circumferences for which the true singleton center agrees at first wrap with the center of the cyclic row. Assume $n+\sum_{i\in I}d_i\in G$ for every subset $I\subseteq\{1,\ldots,k\}$, for positive integers $n,d_i$. Then **at least $k-2$ side lengths are divisible by $2^{35}$**. For a rectangle with neither side divisible by $2^{35}$, one of the two half-size steps modulo $2^{34}$ must equal $\pm3\cdot 2^{31}$.

Each corner is even by the first-wrap theorem. Reduce their half-sizes modulo $P=2^{34}$. The resulting set lies in the eleven residues of the [two-program singleton census](https://github.com/tharunekam/math-work/blob/0daecb55ad2b0a6466b1f5a43a12951996ac5d6b/research/math-fleet/workers/w383/temporal-dyadic/western-traces/eastern-population/uniform-row/first-wrap/diagonal-enumeration/paired-r34.json). The direct startup comparison in AGREEMENT-PROGRESSIONS.md covers the short circumferences as well.

The three four-point rectangles have the following residues. Side representatives identify a step with its negative.

| Half-size residues | Half-size side representatives |
|---|---|
| 0, 1,870,659,584, 10,737,418,240, 12,608,077,824 | 1,870,659,584 and 6,442,450,944 |
| 0, 7,505,707,012, 10,737,418,240, 13,948,157,956 | 3,231,711,228 and 6,442,450,944 |
| 1,870,659,584, 7,505,707,012, 12,608,077,824, 13,948,157,956 | 5,102,370,812 and 6,442,450,944 |

A rectangle with both steps nonzero has four distinct corners. Coincident corners would give three points in arithmetic progression or an antipodal pair, both already excluded. None of the three rectangles has a nonzero translate still contained in the eleven residues. Therefore no box of dimension three has all its steps nonzero modulo $P$. Fixing the other coordinates of a general box proves the assertion for every $k$, including boxes with repeated or dependent integer directions.

The checker computes the rectangles both by translation and by the equality of diagonal sums over four distinct residues. It independently computes the maximum dimension by intersecting each current set with each nonzero translate and recursing. No two residues differ by $P/2$, so no nonempty subset can be invariant under a nonzero translation. Every recursive intersection strictly reduces the cardinality.

## Agreement counts in a sampled progression

For an even initial circumference $2a$, examine the successive circumferences $2(a+jh)$, $h>0$. Write $u=v_2(h)$ and $\mathcal O=\{39,40,42,46,49,53,55,56,57\}$ for the nine published odd record exponents. If $u\le 34$, let $b$ count the eleven rank-34 phases in $a\bmod 2^u$. **Every block of $2^{58-u}$ consecutive sample indices contains at most $b\,2^{15}$ agreements.** If $34<u\le58$, the corresponding bound is $2^{58-u-|\{r\in\mathcal O:r\ge u\}|}$ whenever $a\bmod 2^{34}$ belongs to the eleven phases, and zero otherwise.

Indeed an odd unit traverses every residue of the progression's low-bit class in precisely one such block. Each record gate at $r\ge u$ pairs the two lifts of a low-$r$-bit cylinder and keeps exactly one of them. All other lift steps can double the population. There are $58-34-9=15$ untested steps above rank 34. Short genuine agreements were already checked against these same nine conditions. The statement gives a uniform bound for moving windows of sampled circumferences at every origin, including progressions passing through the observed $n=8$.

Use `node phase-geometry.js paired-r34.json 34` to reproduce all finite geometric counts. The bounds require no new assumption on the singleton and establish necessary restrictions on its exceptional circumferences.
