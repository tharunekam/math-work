# Sharp fractions of returning black sites on a Rule 30 row

Let a finite-support configuration evolve for h ticks on the integer line. A returning site is black in the terminal row and was black at the same spatial coordinate in one of the previous h rows. Among all evolutions with a nonempty terminal row, the smallest possible fraction of its black sites that are returning is as follows. Seed strings run west to east and the cells outside the string are white.

| h | Minimum | One attaining seed | Returning / terminal black |
|---:|---:|---|---:|
| 1 | 1/3 | 1 | 1 / 3 |
| 2 | 1/3 | 1 | 1 / 3 |
| 3 | 1/2 | 111 | 2 / 4 |
| 4 | 1/2 | 1 | 2 / 4 |
| 5 | 4/7 | 11010010101111 | 4 / 7 |
| 6 | 3/5 | 1 | 3 / 5 |
| 7 | 2/3 | 110111 | 4 / 6 |
| 8 | 2/3 | 10011100001 | 4 / 6 |
| 9 | 3/4 | 11100101111 | 6 / 8 |

These bounds apply to each individual row once it is old enough. The row h ticks before the observation may be any finite-support row, including any row of the isolated single-seed evolution. The mass and returns are aggregated across space. The published Rule 30 prize asks for the signed temporal average at a fixed spatial coordinate.

## The one-step identity

Let M be the terminal black population, R the number of returning black sites, and Z the number of occurrences of 101 in the preceding row. Then M+2Z=3R. An old black cell remains black exactly when it starts a black run. Each black run can give two new black outer neighbors. When two runs share a single white neighbor, that proposed birth is counted twice and never occurs. On finite spatial intervals the same identity holds with two explicit boundary terms. They telescope on the integer line. The Lean theorem **Rule30RowReturns.one_tick** proves the interval identity. **Rule30SingletonRowReturns.consecutive** proves its boundary-free specialization for every positive-age row of the registered singleton seed.

## Exhaustive spatial certificate

For a horizon h and a proposed fraction p/q, emit a reward pB−qR at the center of each input word of length 2h+1. B is the terminal center bit and R is that bit times the indicator of a black observation at this coordinate during the preceding h ticks. Both depend only on the input word. The starting vertex of an edge is its western 2h bits, and the ending vertex is its eastern 2h bits. A nonnegative integer function V on the vertices obeys V(end)+pB−qR≤V(start) for each edge. Reading a finite-support row from west to east starts and ends at the all-white vertex. Summing cancels the two boundary values and gives the lower bound.

The Python verifier constructs the finite potentials by iterating the longest-path recurrence. Once a potential stabilizes, it checks every edge separately. The attained fractions are checked by a second implementation that stores occupied integer coordinates and applies the Rule 30 truth table to a white-padded finite line. The finite witnesses turn the lower bounds into exact minima. To reproduce the numerical certificates run the following command in this directory.

```shell
python3 -I check-row-returns.py
```

The output matches **row-returns.json**, including each one-byte-per-state SHA-256 and the exact witness counts. The three-step lower bound additionally has a direct Lean kernel proof over its 64 states and 128 edges, including the identification of each physical spacetime coordinate and telescoping over any finite spatial interval. **Rule30SingletonRowReturns.within_three** applies the result to every complete row at age at least three of the isolated black seed. The one- and three-step native proofs use the pinned compiler in **check.py**. All nine attaining seeds are additionally verified against the genuine infinite-line evolution and finite support in **FiniteRowWitnesses.lean**. The lower bounds for the other seven table entries have the independently executable exhaustive computation described above.
