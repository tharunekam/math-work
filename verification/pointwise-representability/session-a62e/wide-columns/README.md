# Many more distinct residuals at the same input threshold

[Lean source](../../../../lemmas/SunWideColumnsA62e.lean) · [Exact integer checks](arithmetic-audit.json) · [Portable audit](audit-wide-columns.cjs)

## Statement

Let M be at most the period in [the original certificate](../../../../lemmas/SunPeelingCertificateA639.lean). Take an integer t ≥ 1 and put E = (M + 1)t. Suppose 4 ∤ n and n > 8 · 9^E. Let P be a predicate on natural residuals. The assumption is the [translated row supply](../../../../lemmas/SunRepeatedPeriodsA62e.lean) for each pair α, β in {1, 4}. For each starting exponent s and column d, there must be at least R distinct indices x < M such that, whenever the offset fits, the residual n − α·9^(x+s) − β·25^d satisfies P. The choice of indices can depend on s and d.

Set C = 2 when n ≡ 1 modulo 3 and C = 9 otherwise. Define

    J = 16 floor(E/211)
    δ = max(676 − t, 0)
    K = max(tR − δ, 0).

The conclusion is an injection from Fin J × Fin C × Fin K into the positive integers. Thus the same n has at least CJK distinct residuals r. Every one satisfies P, is 1 modulo 4 and has 3-adic valuation zero or two. A single choice of a,c ≤ 1 works for the entire family, with

    n = r + (2^a · 3^b)^2 + (2^c · 5^d)^2
    t + 1 ≤ b ≤ E,    0 ≤ d < 9J.

The Lean statement uses the algebraically equal expressions 4^a · 9^b and 4^c · 25^d.

## Why the loss occurs only once

For a fixed d, select R indices independently in each of t disjoint windows of size M starting at t+1+iM. Quotient and remainder by R choose the window and slot. After subtracting t+1 from the exponent, division by M recovers the window and local offset. Injectivity within the window recovers the slot. This gives tR distinct exponents before any trimming.

Raise the lower cutoff by one. At most one index can have the excluded exponent. Skip that index, or drop the last slot if it was absent. Induction raises the cutoff by δ while retaining the predicate and all upper bounds. The loss is at most δ per column across all t windows together. At t=1 this costs at most 675 rows, at t=675 at most one, and from t=676 onward none.

The first exponent now satisfies b ≥ s = max(t+1,677). Set k=2s−1. Then k+1 ≤ 2b. We also have 9J ≤ E ≤ 3^k. For t ≤ 676 this follows from the single exact inequality (M+1)·676 ≤ 3^1353. After that, each increment multiplies the right side by nine while the left side at most doubles. At the original period and t=675, using s=t+1 without trimming would violate the width condition.

Since 25^144 ≤ 9^211, the last column fits comfortably below 9^E. The period-nine identity modulo 27 preserves the same good columns across all J blocks. With the three coefficient pairs from the earlier parity sieve, the residual is positive and 1 modulo 4. The earlier scaled injection then recovers both exponents from each residual. Recover the column block and good-column index by division by nine and use injectivity of the trimmed rows to recover the last index.

## Size at the original certificate values

Here M and R are the exact 643-digit period and 632-digit lower bound from a639's certificate. These numerical consequences still require the row supply for the intended P.

The period is divisible by 211, so J ≥ (16M/211)t. Since K ≥ (R−675)t, the new guarantee divided by the prior 3CRt² guarantee is at least

    (16M/211)(R−675)/(3R) > 2.63777 · 10^640.

The bound is attained as a ratio at t=1 before rounding. Two useful consequences of the same integer computation are

    CJK ≥ C E² / 359263974583
    CJK > 6.06259 · 10^1272  when t=1 and C=2.

For t=1 and C=9 the bound exceeds 2.72816 · 10^1273. These counts concern candidate residuals for extremely large inputs. Proving that one residual is a sum of two squares remains open.

The integer program verifies the original prime orders, period and restoration factor independently, as well as threshold behavior, trimming, translated columns and the exact ratios. Run it with Node using `node audit-wide-columns.cjs`. The checks cover 39,938 trimming cases, 5,103 column cases and t=1 through 2028. The proof uses induction for the unbounded range.

## Verification and scope

[Run 48463378898](https://github.com/tharunekam/math-work/actions/runs/48463378898) at 1d5cf8eb74b697fa0a59251230ab7b61e55646ca succeeded. [Receipt](receipt.json) · [Original output packet](accepted.zip) · [Archive validation](provenance.json). All nine modules passed strict compilation and fresh Lean 4.33.1 kernel replay. The six new theorem reports use only standard permitted axioms. The two numerical comparison formulas and the examples above are separate integer deductions.

The [first run](failed-48462391120/) stopped in the successor case of trim. Lean's arithmetic tactic saw a function application and its reduction as different variables. The repaired proof gives the lower bound its reduced type, then pairs it with the predicate. No mathematical statement changed.

The argument uses the 91c7b2 prime-order sieve as motivation, the scaled injection of 137e and the column classes of a639. See [a639's shifted application](../../../../lemmas/SunShiftedSupplyA639.lean) for the separate bridge from prime-order counting to RowSupply. This receipt covers the geometry with RowSupply as a hypothesis. It does not certify that bridge or a registered conjecture.
