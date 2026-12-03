# A factorial inequality under binomial weights

## Exact source and status

Pablo Spiga asked this question on MathOverflow on July 13, 2024:
https://mathoverflow.net/questions/474969/inequality-involving-factorials

Let `p`, `a`, and `m` be integers with `2 ≤ p ≤ m` and `0 ≤ a < p`. Put

\[
F(b)=\frac{(a+pb)!}{a!\,b!},\qquad
w_b=\binom mb\left(\frac1p\right)^b
             \left(1-\frac1p\right)^{m-b}.
\]

The question asks whether

\[
\prod_{b=1}^{m}F(b)^{w_b}\le F(m)^{1/p}.
\]

All powers in this inequality are real powers of positive real numbers. The
parameters above are precisely the original ranges. The following argument
addresses every parameter in those ranges. The source has no posted answer in
the recorded admission snapshot; the literature search is best effort, not a
claim that no equivalent classical argument exists. This is a short application
of discrete convexity. Its value should be assessed as that, not as a deep new
general theorem about factorials.

This document is an ordinary mathematical proof candidate. It does not by
itself establish Lean verification, catalog admission, an upstream submission,
or a merge. Those statuses have separate receipts.

## 1. The successive factorial ratios increase

For every integer `k ≥ 0`,

\[
\frac{F(k+1)}{F(k)}
 =\frac{\prod_{r=1}^{p}(a+pk+r)}{k+1}.
\]

Since `0 ≤ a < p`, the integer `p-a` belongs to `{1,…,p}`. The factor at
`r=p-a` is exactly `p(k+1)`. Cancelling it gives

\[
R_k:=\frac{F(k+1)}{F(k)}
 =p\prod_{\substack{1\le r\le p\\r\ne p-a}}(a+pk+r).
\]

Every factor on the right is positive and increases with `k`. Consequently
`R_k` is nondecreasing. In the stated range `p ≥ 2`, there is at least one
factor in the remaining product, so it is in fact strictly increasing.

## 2. An endpoint bound for the logarithms

Write `L_b=log F(b)`. Since `F(0)=1`, we have `L_0=0`. The increments

\[
\Delta_k=L_{k+1}-L_k=\log R_k
\]

are nondecreasing. Thus, for each `0 ≤ b ≤ m`,

\[
mL_b\le bL_m. \tag{1}
\]

Here is a direct finite-sum justification that avoids any continuity
assumption. If `b=0` or `b=m`, (1) is equality. Otherwise, every one of the first
`b` increments is at most every one of the last `m-b` increments. Summing the
`b(m-b)` pairwise inequalities gives

\[
(m-b)\sum_{i=0}^{b-1}\Delta_i
 \le b\sum_{j=b}^{m-1}\Delta_j.
\]

The two sums telescope to `L_b` and `L_m-L_b`; rearranging gives (1). Dividing
by the positive number `m` proves

\[
\log F(b)\le \frac bm\log F(m). \tag{2}
\]

## 3. The exact first moment of the weights

For a real `q` with `0 ≤ q ≤ 1`, the binomial identity
`b * binom(m,b) = m * binom(m-1,b-1)` yields

\[
\begin{aligned}
\sum_{b=1}^{m} b\binom mbq^b(1-q)^{m-b}
 &=mq\sum_{c=0}^{m-1}\binom{m-1}{c}q^c(1-q)^{m-1-c}\\
 &=mq\bigl(q+(1-q)\bigr)^{m-1}=mq.
\end{aligned}
\]

In particular, the original weights satisfy

\[
\sum_{b=1}^{m}bw_b=\frac mp. \tag{3}
\]

No missing normalization term at `b=0` affects (3): that summand has a factor
`b=0`. Likewise, adding `F(0)^{w_0}` to the original product would add only a
factor equal to one.

## 4. The desired inequality

All `w_b` are nonnegative. Multiply (2) by `w_b`, sum, and use (3):

\[
\begin{aligned}
\log\left(\prod_{b=1}^{m}F(b)^{w_b}\right)
 &=\sum_{b=1}^{m}w_b\log F(b)\\
 &\le \frac{\log F(m)}m\sum_{b=1}^{m}bw_b\\
 &=\frac1p\log F(m)
 =\log\left(F(m)^{1/p}\right).
\end{aligned}
\]

The logarithm is increasing on positive reals, so this proves the proposed
inequality.

The same argument works for every positive integer `m`, `p ≥ 1`, and
`0 ≤ a < p`, with a general binomial parameter `q ∈ [0,1]` and right-hand side
`F(m)^q`. For the original range `2 ≤ p ≤ m`, the desired inequality is strict:
the endpoint bound is strict at `b=1`, and its binomial weight is positive.
The initial Lean target is only the exact non-strict inequality asked in the
source; formal verification of the strict strengthening is not required for
that target.

## Provenance and submission boundary

The problem and parameter ranges are credited to Pablo Spiga's original
question. This proof was developed in the `tharunekam` w03 research lane after
the source and duplicate checks recorded with this packet. At the time of
admission research, `mo-474969` was not in the Left to Solve catalog, and a desk
brief request returned HTTP 404. The internal research reservation therefore
is not a public desk lease. Follow the documented community-proposal review,
then statement review, before submitting a dependent proof. Do not modify
catalog data locally to manufacture an official accepted verdict.
