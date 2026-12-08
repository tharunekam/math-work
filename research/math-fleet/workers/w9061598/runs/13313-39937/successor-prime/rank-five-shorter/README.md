# Shorter rank-five profiles at the 19-prime forest boundary

The exact reciprocal forest on 169 seed states has 3,310 terminal rows of lengths 14 through 17 before the cutoff $2^{50}-1$. Ordered input hashes and rerunnable raw inequalities are in the length directories. The original rank-five disjoint-path upper bound uses the established repeated-prime floor $2^{50}$ and residual-dependent simple-root floor $2^{56}$. The multiplicative corrections in the scaled shortfall use the fixed repeated powers and the common lower bound $2^{96}$ for the three large powers. The lower integer is rounded down and the upper is rounded up, in units of $10^{-26}$.

For each of 2,678 rows the available continuation is strictly smaller than the deficit already at the starting cutoff. For each other row a direct strict inequality at $2^k-1$ forces another simple prime below that integer. The stated inequalities are sufficient independently of the algorithm used to choose the cutoff. Enumerating every possible prime divisor of the next simple prime plus one eliminates another twelve rows. Of the original 3,310 shorter rows, precisely 620 retain at least one necessary continuation.

| Named length | Initial rows | Excluded by initial cutoff | Further empty lists | Remaining rows | Named continuations | Largest $k$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 14 | 10 | 9 | 0 | 1 | 1 | 51 |
| 15 | 124 | 97 | 0 | 27 | 80 | 55 |
| 16 | 695 | 566 | 1 | 128 | 344 | 58 |
| 17 | 2,481 | 2,006 | 11 | 464 | 1,186 | 60 |

A next simple prime $q$ with no variable prime in $q+1$ is covered by the named list. For a variable-dependent one, $q=jr-1$ with $r$ in the fixed class $13313$ modulo $39936$. The cutoff always precedes the first omitted degree-six named monomial. It also lies below $2r^2-1$. Thus $j$ is a positive even integer assembled from the fixed repeated factors and a subset of available simple tips, with each tip appearing at most once. The exact ordered-cofactor bounds and residue tests supply the closed intervals. The final lists are necessary conditions; a listed integer can still be composite.

The later unconditional $r>2^{52}$ certificate and the four previously verified, unconditional disjoint progression products further reduce the initial 65 row–multiplier alternatives to 43. In the length-16 family only 4 and 16 remain; in the length-17 family only 4, 16, and 64 remain. All 21 originally variable-dependent rows retain at least one such alternative. The surviving 1,611 named continuations and 43 row–multiplier alternatives require further analysis.

Run `node directed.cjs LENGTH START STOP` for a half-open interval, then `node next.cjs LENGTH START` against its saved range. The exact class floor is in `../extended-products/floor-C-2p52.json`. Four other intervals used only their unconditional products in `../rank-six-shorter/paired/progression-product/sibling-16-256-complete.json`.
