# Sharp edit distances for nested coprime gaps

Fix four distinct primes at least 307. Take a width-616 gap of their rank-44 family with exactly 40 prime divisors below 307. The other prime divisors and their two oriented systems of residue classes are determined by the unique-core classification in this directory. Suppose that all the interior sites of an old rank-$k$ maximum gap must lie inside this new gap. A retained odd prime row has the same prime **and the same residue class on the common integer line** in both coverings.

The table gives the sharp minimum number of old odd rows that must change. Each column minimizes over all old maximizing moduli, both orientations, and every possible position of the old gap inside the new one. Each minimum is attained for **every** choice of the four large primes. The table covers the fourteen classified ranks up to 43 at which the primorial misses the global maximum.

| Old rank | Old maximum width | Same parity | Reversed parity |
|---:|---:|---:|---:|
| 24 | 236 | 17 | 18 |
| 27 | 284 | 19 | 21 |
| 30 | 332 | 22 | 24 |
| 33 | 390 | 25 | 26 |
| 34 | 420 | 27 | 27 |
| 35 | 438 | 28 | 28 |
| 36 | 462 | 29 | 30 |
| 37 | 482 | 32 | 32 |
| 38 | 500 | 31 | 33 |
| 39 | 520 | 31 | 33 |
| 40 | 544 | 35 | 35 |
| 41 | 566 | 35 | 37 |
| 42 | 588 | 35 | 38 |
| 43 | 610 | 39 | 40 |

For example, rank 43 has 42 old odd-prime rows. When parity agrees, the best placement retains precisely the rows $3,5,47$. Under reversal, the best placements retain $3,19$ or $3,5$. The seven offsets between a width-610 and a width-616 gap exhaust all possible placements.

## Why the count applies to all prime choices

Translate the old gap to $[0,g]$ and write the new interval as $[-u,616-u]$. Full containment of the open integer interiors is equivalent to $0\le u\le616-g$. The parity rows agree exactly when $u$ is even. The old catalogue records residues of the starting unit, so the covered residue is the negative of the catalogue value. For the new rows the supplied table records the covered residue directly. Reflection replaces a new covered residue $r$ by $616-r$, and translation subtracts $u$.

Each old entry consists of fixed prime rows and at most three residual sites. The checker recomputes every site missed by the fixed rows, including both endpoints. The fixed rows plus the number of residual sites equal the old rank. In any maximum-gap completion, each extra prime is needed and hits a distinct residual site. Otherwise one fewer prime would cover the old interior, contradicting the strict increase to the tabulated old maximum. Conversely, one may use any distinct unused primes to repair the residual sites one by one. The resulting old cover attains the maximum, so its endpoints are units.

First count the confirmed common fixed rows. To retain more rows, match a residual site to an unused new small row covering that site, or to one of the four new large-prime rows. Each site and each row can be used at most once. Unmatched sites can be repaired with distinct fresh primes. When a site is exactly at the integer position assigned to a new large row, that row is reusable independently of the prime assigned to the position.

For the upper bound on possible retention, also permit a large row when the nonzero absolute difference between its marked position and the old site is itself a prime at least 307. The designated sites of the two new orientations lie between 228 and 388 in the new interval. All old residual sites lie inside that same interval, so the absolute difference is at most 388, strictly below twice the least possible large prime. The upper bound allows even assignments that would demand using the same large prime twice. The attained and upper counts agree after optimizing for each rank and parity. This proves sharpness uniformly in all four large primes.

The two searches covered 29,188 choices of old catalogue entry, new orientation, and offset in each pass. An independent implementation recovered all 28 parity-refined values, using a separate comparison of physical starts on the six fully fixed ranks and an independent matching enumeration on the eight ranks with residual repair sites. The JSON records an attaining entry and its retained rows for every value.

## Replay and sources

Run `node nested-gap-edits.mjs` with a current Node.js release. An optional argument supplies a local copy of the original `physical-starts.json`. The checker verifies its Git blob before using the catalogue and reads `four-large-prime-family.json` and `nested-gap-edits.json` from its own directory. The large-prime classification and the lower-rank maximum-gap catalogue are the separate inputs to this finite comparison.

- [Lower-rank catalogue and its two independent normalizations](https://github.com/tharunekam/math-work/tree/9adbf4bfece3990cd1b3464dcc2078ed9df430db/research/lefttosolve/Erdos687.erdos_687.parts.i/rank-maximizer-census)
- [Classified rank-44 core and its explicit ordinary residue rows](https://github.com/tharunekam/math-work/blob/bffa247cec4fd81b33efbf0bd36152d743f8273e/research/lefttosolve/Erdos687.erdos_687.parts.i/rank44-small-prime-support/four-large-prime-family.json)
- [Original balanced data and maximal-gap comparison, Mario Ziller](https://arxiv.org/abs/1903.11973)
