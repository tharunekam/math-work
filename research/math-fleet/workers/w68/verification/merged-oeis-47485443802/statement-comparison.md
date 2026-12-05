# OEIS statement comparison

Each merged proof declares `OMA.solution` with the type of its registered `main` theorem. The replay compared each proof and prerequisite with the pinned upstream checkout, then checked its dependencies. Both verdicts list `propext`, `Classical.choice`, and `Quot.sound`. The proof sources contain zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`. [Checker receipt](replay-receipt.json)

## A262242

The sequence enumerates in increasing order the triangular natural numbers expressible as a sum of two powers of two. The Lean definition uses `Nat.nth` at index `n - 1`, which implements the OEIS offset of one for every positive index. The terms at indices 1 through 5 are 3, 6, 10, 36, and 66. [OEIS entry](https://oeis.org/A262242) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/c9167f940699bd898faa5a9aaebbd788afd9fd46/statements/oeis-a262242.lean)

| OEIS claim | Registered theorem |
| --- | --- |
| Closed form for indices greater than 5 | For every natural `n ≥ 6`, `a(n) = 2^(n−5) (2^n + 4)`. |
| Recurrence for indices greater than 7 | For every natural `n ≥ 8`, `a(n) = 6a(n−1) − 8a(n−2)`, evaluated over the integers. |
| Rational ordinary generating function | Over the rationals, the coefficient of degree zero is zero and the coefficient of degree `n > 0` is `a(n)`. Multiplying by `(2x−1)(4x−1)` gives `x(240x⁶+28x⁵−70x⁴+24x³−2x²−12x+3)`. The denominator has constant term one, so the product identity determines the same formal series. |

Left to Solve classifies this contribution as a Lean formalization of a known result. [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/175984) · [Public record](https://lefttosolve.com/p/oeis-a262242)

## A263190

For an integer formal series `A`, the hypothesis `IsGF A` equates the coefficient of degree `n−1` in `A^(n²)` to `(n!)²` for every natural `n ≥ 1`. At `n=1`, this forces the constant term to be one. For `n ≥ 2`, that coefficient is `n² a(n−1)` plus an expression in earlier coefficients. Thus the diagonal determines at most one series over the integers. The registered theorem proves existence and establishes the three properties for every integer series satisfying the diagonal. [OEIS entry](https://oeis.org/A263190) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/c9167f940699bd898faa5a9aaebbd788afd9fd46/statements/oeis-a263190.lean)

| OEIS claim | Registered theorem |
| --- | --- |
| Factorial-normalized asymptotic | The real sequence `a(n)/(n!)²` tends to `1/exp(1)` as `n` tends to infinity. |
| Nonnegativity | Every coefficient is nonnegative, including the zero coefficient at index 2. |
| Odd coefficients at positive indices | For each `k > 0`, `a(k)` is odd exactly when `k = 2m + 1` for a natural `m` with no adjacent set bits. These are precisely the values of A003714. The value `m=0` gives `k=1`. The constant term at index zero is separately fixed by the diagonal. |

The three source conjectures match the registered conclusions. Left to Solve records an accepted proof and a pending independent evaluation of statement fidelity and novelty. This comparison is a contributor-side verification record. [Fibbinary numbers](https://oeis.org/A003714) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/175994) · [Public record](https://lefttosolve.com/p/oeis-a263190)
