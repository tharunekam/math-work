# Fractional chromatic certificates on the remaining physical Vega16 supports

The original sixteen physical labels are those of [the native support-lift source](Vega16SupportLift.lean). On the 108 masks left by the Vega13 and double-apex-deleted Vega homomorphisms, none has fractional chromatic number at most \(5/2\). This rules out a natural independence-only strategy for the entire weighting simplex of any one of those supports. It does not rule out the sparse-half conclusion, or even the use of the independence theorem on an individual weighting.

The reason for the test is Razborov's theorem that any triangle-free graph with independence ratio at least \(2/5\) has a sparse half. A fractional colouring of total cost \(5/2\) would imply this ratio for every probability weighting: the weighted sum of the masses of its independent sets is at least one. Conversely the finite LP dual minimizes this universally guaranteed independence ratio at the reciprocal of the fractional chromatic number. Rational blow-ups and then approximation transfer the independence theorem to real weights. [Razborov, More about sparse halves in triangle-free graphs, Theorem 3.6 and Corollary 3.7](https://people.cs.uchicago.edu/~razborov/files/halves.pdf).

| Fractional chromatic number | Number of supports |
|---|---:|
| \(11/4\) | 4 |
| \(14/5\) | 5 |
| \(17/6\) | 46 |
| \(20/7\) | 25 |
| \(23/8\) | 4 |
| \(41/14\) | 10 |
| \(44/15\) | 5 |
| \(56/19\) | 4 |
| \(59/20\) | 4 |
| \(62/21\) | 1 |

The [exact packet](residual-fractional-covers.json) lists independent-set cover coefficients and nonnegative vertex dual coefficients, each scaled to the same integer denominator. The standalone [original-edge verifier](verify_residual_fractional_covers.mjs) enumerates all maximal independent sets on every listed original support, tests both feasible sides and obtains identical objective values. There are 2,302 maximal independent-set inequalities, 1,223 nonzero cover coefficients, and 1,381 nonzero vertex coefficients across the 108 instances. [Original replay](residual-fractional-replay.json).

For the full sixteen-site host the dual weights, before normalization to mass one, are
\[
           R=(1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1).
\]
The sum is 62 and each physical neighbourhood has weight exactly 21. Using the same \(R_i/21\) on the sixteen neighbourhood independent sets gives the optimal fractional colouring. The companion [maximum-neighbourhood-mass certificate](Maximum-degree-portfolios.md) uses this exact original-edge regular vector to work on a continuous weight domain beyond a single extremal weighting.
