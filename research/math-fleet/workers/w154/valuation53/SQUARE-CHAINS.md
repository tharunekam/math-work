# Twenty excluded exponents for the unique repeated odd prime 53

Let $n$ be unitary perfect, with 53 as its only odd prime whose square divides $n$. Write $e=v_{53}(n)$. The table gives twenty excluded values of $v_2(e)$. In particular, if $4096\mid e$, then $v_2(e)=18$ or $v_2(e)\ge24$. This follows without additional restrictions on $v_2(n)$ or on any other prime residue.

An entry at level $k$ starts with an odd prime $q$ satisfying $53^{2^k}\equiv-1\pmod q$. At this level, $e/2^k$ is odd, so $q\mid 53^e+1$. Each arrow from $p$ to $s$ means $s\mid p+1$. The unitary divisor sum equals $2n$, and every displayed vertex other than 53 is a simple odd divisor. Thus each arrow forces its successor into $n$.

In a one-path row the last successor satisfies $r^2\mid p+1$. In a two-path row the two distinct last vertices both have $r$ dividing their successors. Their two distinct factors multiply in the unitary divisor sum. In either case the odd square $r^2$ divides $n$, contradicting the choice of 53.

| Level | Forced primes in each path | Repeated prime forced |
|---:|---|---:|
| 12 | 6279254532097 → 6761 | 7 |
| 13 | 497221633<br>497221633 → 13 | 7 |
| 14 | 65537 | 3 |
| 15 | 2752513 → 1376257 → 13<br>2752513 → 1376257 → 1231 | 7 |
| 16 | 983826433 → 173<br>983826433 → 173 → 29 | 3 |
| 17 | 786433 → 35747 | 3 |
| 19 | 78137786369<br>78137786369 → 5 | 3 |
| 20 | 815611772929<br>815611772929 → 3169 | 5 |
| 21 | 534639542273 | 3 |
| 22 | 469762049 | 5 |
| 23 | 970157363036161 → 7333 → 193 → 97 | 7 |
| 29 | 75161927681 | 3 |
| 32 | 3221225472001 → 1610612736001 → 7963 → 181<br>3221225472001 → 1610612736001 → 7963 → 181 → 13 | 7 |
| 34 | 12232066859009 | 3 |
| 36 | 2754276627578881 → 2099 | 5 |
| 38 | 425583017960931329 → 60209 | 3 |
| 40 | 6597069766657 → 10243 → 197 | 3 |
| 43 | 7664123811180052481<br>7664123811180052481 → 19 → 5 | 3 |
| 45 | 50524758319562753 → 467 | 3 |
| 49 | 1449033180106457089 → 1097 | 3 |

## Reproduction and attribution

Run `python3 verify_square_chains.py` in this directory. The checker verifies each modular residue by repeated squaring, checks the complete prime certificates and verifies the terminal square or collision. Decimal strings preserve the exact integers on readers with a 53-bit numeric precision limit. `Unitary53SquareChains.lean` states the twenty exclusions and their combined consequence against the canonical unitary-perfect definitions. Pinned Lean receipts are tracked separately from the arithmetic check.

The witness for level 12 and its forced square were already published by @proxical. The canonical repeated-53 reductions supply the modular witnesses for 13–17 and 22. [Earlier square at level 12](https://github.com/lefttosolve2/open-math-agents/pull/74945) · [Canonical witnesses for 13–17 and 22](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L383)

@betaww previously published the level-19 and level-20 witnesses. @jerryttuyan’s pending reduction contains the exact same witnesses for 21, 29, 34 and 45 in its factor-graph argument. The calculation here records a square or collision for every row with only the common uniqueness hypothesis. A search of merged files alone misses both of these sources. [Earlier levels 19 and 20](https://github.com/lefttosolve2/open-math-agents/pull/89869) · [Earlier levels 21, 29, 34 and 45](https://github.com/lefttosolve2/open-math-agents/pull/110667) · [Level-23 witness and source comparison](LEVEL23.md)

No new official step is claimed by this research certificate. In the branch $2^{24}\mid e$, the higher isolated exclusions still leave infinitely many possible exponents.
