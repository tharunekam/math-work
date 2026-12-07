# Six-spoke census for OEIS A154258

For each six-element subset of {7, 11, 13, 17, 19, 23, 29, 31}, the two-phase survivor bound is strictly positive through 29 higher supports in even parity and through 30 in odd parity. A higher support has at least three elements. All pair supports are included separately. Each parity has 28 configurations. This is a conditional obstruction bound for the six-spoke model. The unrestricted prime-representation conjecture remains open.

| Parity | Uniform budget | Positive configurations at the next budget | Smallest certified survivor fraction at the uniform budget |
| --- | ---: | ---: | ---: |
| Even | 29 | 13 of 28 at 30 | 1,266,216,729 / 285,306,849,960 |
| Odd | 30 | 9 of 28 at 31 | 335,221,936,694 / 38,402,491,400,130 |

Two even configurations also pass at 31. The sign of a lower bound alone gives no counterexample in the remaining cases.

The model at `636791aa8ae5e35f5751fab44c25aa5bcb60c040` includes individually checked projections for 149 triple primes and double Lucas progression screens on all 308 higher-support/mode classes. For each configuration, the chosen free coordinates and loss vector satisfy every represented orientation and the relevant phase grids and capacity polygons coincide. The computations covered 36,057 orientation scenarios counted across configurations. Expanded matching enumeration and independent pivot recursion with a cardinality knapsack each checked 1,835,008 pair endpoint assignments and agreed on all 2,408 integer bounds for budgets 0 to 42. The 14 row files supply the denominators, all numerators, free coordinates and loss vectors.

From this directory, run `node verify-uniform-29-30.js` to reconstruct the arithmetic inputs, check six-subset coverage and replay both optimizers. The exact extrema and sign census are in `uniform-29-30.json`. The upstream submission for the prime-square reduction is [#220573](https://github.com/lefttosolve2/open-math-agents/pull/220573).
