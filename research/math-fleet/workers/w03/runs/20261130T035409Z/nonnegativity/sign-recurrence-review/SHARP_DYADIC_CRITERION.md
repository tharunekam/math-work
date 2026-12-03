# An exact dyadic defect certificate

## Existing result and scope of this addition

The full-order recurrence is already proved in the same repository at commit
`9ce33c73cbe0b4175331ca7e02b642dc1fcd199f`, in
[`TWO_ADIC_TRANSFER.md`](https://github.com/tharunekam/open-math-agents/blob/9ce33c73cbe0b4175331ca7e02b642dc1fcd199f/research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/TWO_ADIC_TRANSFER.md),
SHA256 `da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624`.
Its equations (1), (2), and (7) give the recurrence, its dyadic-chain expansion,
and the odd-degree boundary. The accompanying exact-source
[`TRANSFER_REVIEW.md`](https://github.com/tharunekam/open-math-agents/blob/9ce33c73cbe0b4175331ca7e02b642dc1fcd199f/research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/independent_review/TRANSFER_REVIEW.md)
independently reviews the ordinary proof, including the cutoff stabilization
and degree-one boundary.

Use the source's notation: `F_n(t)` is the normalized sum over all positive even
orders, and `A_n(t)` is the same normalized coefficient average with the local
prime-2 factor omitted. Thus the proposed recurrence with names `E,B` is
exactly the already established recurrence after `E=F(1)` and `B=A(1)`.
The source separately uses `B_(2m)` for an all-even-part block; that block is
not the sequence `A_n` used here.

This addition extracts a sharp local comparison criterion and an exact weighted
defect certificate from that recurrence. It does not repeat the cyclotomic
transfer proof or establish any new inequality for the actual sequence.

## 1. The exact defect identity

Fix a positive odd integer `m` and write

\[
a_j=A_{2^j m}(1),\qquad f_j=F_{2^j m}(1)\quad(j\ge0).
\]

The existing transfer gives

\[
f_0=\frac{a_0}{3},\qquad
f_j=a_j-\frac{a_{j-1}}3+\frac{f_{j-1}}2\quad(j\ge1).
\tag{1}
\]

Define the quarter-dilation defect and the comparison remainder by

\[
\delta_j=a_j-\frac{a_{j-1}}4\quad(j\ge1),\qquad
h_j=f_j-\frac{a_j}{3}.
\]

Direct substitution in (1) gives the exact triangular recurrence

\[
\boxed{h_0=0,\qquad h_j=\frac12h_{j-1}+\frac23\delta_j.}
\tag{2}
\]

Induction on `j` therefore proves

\[
\boxed{f_j=\frac{a_j}{3}
  +\frac23\sum_{k=1}^{j}2^{-(j-k)}\delta_k.}
\tag{3}
\]

The sum is empty at `j=0`. Every weight on a defect in (3) is positive.
In particular, at a fixed endpoint,

\[
f_j\ge\frac{a_j}{3}
\quad\Longleftrightarrow\quad
\sum_{k=1}^{j}2^{k}\delta_k\ge0.
\tag{4}
\]

An exact certificate for the weaker desired sign condition is

\[
\boxed{f_j\ge0
\quad\Longleftrightarrow\quad
2^j a_j+2\sum_{k=1}^{j}2^k\delta_k\ge0.}
\tag{5}
\]

Equations (4) and (5) allow negative individual defects: their accumulated
weighted value is the relevant quantity. A failed pointwise comparison is
therefore not by itself a sign counterexample.

## 2. A sufficient local criterion

Suppose `a_0 >= 0` and

\[
a_j\ge\frac14a_{j-1}\qquad(j\ge1).
\tag{6}
\]

Then every `a_j` and every `delta_j` is nonnegative. Equation (3) gives

\[
\boxed{f_j\ge a_j/3\ge0\qquad(j\ge0).}
\tag{7}
\]

Consequently, proving the following two inequalities for the actual
odd-divisor averages would suffice for the complete scalar sign problem:

1. `A_m(1) >= 0` for every positive odd `m`;
2. `A_(2n)(1) >= A_n(1)/4` for every positive `n`.

These are explicit remaining inequalities, not assumptions claimed to hold
here. The source recurrence and its known negative all-even-part block do not
prove either one. At `m=1`, the established boundary is `a_0=f_0=0`, so the
same argument applies without a constant-term exception.

The algebraic identity also holds in `Q[t]`, and its implication holds in the
coefficientwise order if the corresponding polynomial comparisons hold.
The scalar criterion at `t=1` requires only scalar comparisons; it does not
require nonnegativity of each even-order coefficient.

## 3. Why the factor one quarter is sharp

Consider criteria that know only a nonnegative initial value and a uniform
one-step lower bound `a_j >= c*a_(j-1)`, with `c >= 0`. Among such criteria,
the threshold `c=1/4` is optimal for guaranteeing nonnegativity of every `f_j`
under recurrence (1).

Sufficiency for every `c >= 1/4` follows from (6), since the lower bound
preserves nonnegativity of the `a_j`.

For necessity, take any `0 <= c < 1/4` and set `a_j=c^j`, with `a_0=1`.
These nonnegative values saturate the proposed weaker bound. Put `x=2c`.
The existing chain formula, or an induction in (1), gives

\[
3\,2^j f_j
  =3x^j+\sum_{k=1}^{j-1}x^k-1
  =\frac{(2-3x)x^j+2x-1}{1-x}\qquad(j\ge1).
\tag{8}
\]

Here `0 <= x < 1/2`. The denominator is positive, while the numerator tends to
`2x-1 < 0`; hence some `f_j` is negative. For `c=0`, this already occurs at
`j=1`. This proves sharpness over arbitrary sequences obeying (1).

At the threshold `c=1/4`, every defect vanishes and equality holds:

\[
a_j=4^{-j},\qquad f_j=\frac1{3\,4^j}.
\]

A small exact counterexample to the weaker constant `c=1/5` is

| `j` | `a_j` | `f_j` |
| --- | ---: | ---: |
| 0 | 1 | 1/3 |
| 1 | 1/5 | 1/30 |
| 2 | 1/25 | -1/100 |

This is an abstract transfer counterexample, not a cyclotomic example. It shows
that nonnegativity of the `A` sequence alone, or an insufficient dyadic lower
bound, cannot establish the desired sign using only recurrence (1). It does
not assert that these artificial values can occur in the actual averages.

## Verification and claim limits

The accompanying standard-library script checks the local defect identity as
an exact rational linear form in independent variables, the threshold ray's
invariance, and the explicit three-value counterexample together with its
cleared sign certificates. The universal finite-chain identity is proved by
the ordinary induction above. The script performs no prime search, partition
scan, new cyclotomic calculation, network access, or Lean invocation.

This is an ordinary algebraic consequence of the existing same-repository
transfer theorem. The actual odd-base inequalities and quarter-dilation
comparisons remain unproved. No nonnegativity solution, catalog completion,
Lean verification, or literature-novelty claim is made.
