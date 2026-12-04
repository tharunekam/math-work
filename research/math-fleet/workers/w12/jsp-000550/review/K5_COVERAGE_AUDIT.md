# Independent review of the length-five denominator bound

## Result and exact scope

Lane C's argument in `../c/K5_APPROXIMATION.md` is sound, including the
boundary `n=0`. Combining its mathematical reduction with the independent
exact computation recorded here excludes an Erdős 677 counterexample with

\[
k=5,\qquad (n+3)/\gcd(n+3,m+3)\le10^{60}.
\]

This is a **bounded computational exclusion**, not the unrestricted
conjecture, a Lean-certified end-to-end theorem, organizer acceptance,
or a claim of publication novelty.

## Analytic boundary review

The identity used for `F(z)=(1-z)(1-4z)` was independently expanded using
only exact rational coefficients in `k5_coverage_check.py`. With
`t=1-9z`, its right-hand polynomial has coefficients
`32,1072,14592,64972,3707`, all positive. For `0<z<=1/9`, it proves
`F(z)>(1-6z/5)^5`; the fifth-root comparison is legitimate because
`1-6z/5>=13/15>0`.

For `x=n+3>=3` and `y=m+3>x`, take `z=x^(-2)`, `w=y^(-2)`. Then
`0<F(z)<F(w)<1`. The product identity gives
`(y/x)^5 F(w)=alpha^5 F(z)`. These facts imply the two strict inequalities

\[
0<\alpha-y/x<6\alpha/(5x^2)<2/x^2,
\]

using `alpha<5/3`. Equality at `x=3` creates no gap: the positive constant
coefficient of the auxiliary polynomial preserves strictness there.
All seven roots are irrational, since a reduced rational fifth power
`b/a` would require `b` to be an integer fifth power, whereas `1<b<=12`.

## Published continued-fraction input

I retrieved the original primary source: R. T. Worley, *Estimating
|alpha-p/q|*, J. Australian Mathematical Society, Series A 31 (1981),
202–206, Theorem 1, https://doi.org/10.1017/S1446788700033486 .

At approximation constant 2, its adjacent-convergent cases have positive
coefficient product below 4, giving exactly
`(1,1),(1,2),(1,3),(2,1),(3,1)`, with both signs. Its additional
nonadjacent case has coefficient product below 2 and partial quotient 1;
substituting the convergent recurrence gives the adjacent pair `(1,2)`.
Thus the enumeration in the checker includes every necessary case.

This use of the published theorem remains a mathematical dependency,
not a theorem checked by our Lean artifacts.

## Tail and reduction review

Adjacent convergent vectors form a unimodular integer matrix. Since each
required coefficient pair is coprime, every nonzero combination is already
reduced; there is no unaccounted denominator reduction.

For late index `j`, the absolute value of a signed denominator is at least
`Q_(j-3)`. Positive sums are larger. For differences, the only substantial
cancellation is `Q_j-t Q_(j-1)`, `t<=3`; the recurrence bounds it below by
either `Q_(j-2)` or `Q_(j-1)-Q_(j-2)>=Q_(j-3)`. This validates the final-four
guard. Every last-four denominator in the independent receipt exceeds
`10^60`; the smallest of all 28 values exceeds `10^71`.

For the initial convergents, the script uses the standard vectors `(1,0)`
and `(0,1)` and includes the first actual convergent. A hypothetical
representation before that first convergent cannot produce a necessary
`1<p/q<alpha<5/3` with denominator one. There is no missing initial case.

## Independent computation

`k5_coverage_check.py` uses an implementation distinct from the original
large search for its finite direction set:

- exact integer bisection isolates each fifth root at 150 decimal places;
- separate rational Euclidean algorithms compute both endpoint continued
  fractions, from which the common prefix is extracted;
- determinant checks verify adjacent-convergent unimodularity;
- the five necessary signed coefficient pairs are enumerated directly;
- exact integer discriminants and square roots check every positive scale;
- recovered solutions are checked in the original centered polynomial;
- any disjoint candidate would be passed to the independent original-
  statement Euclidean-LCM validator.

The receipt records the source hash, exact root bounds, full CF prefixes,
all final-four denominators, direction counts, and every positive scale.
There are 5,321 required directions and six positive scales. Their start
pairs are `(4,5)`, `(0,1)`, `(2,4)`, `(2,5)`, `(9,10)`, and `(14,15)`.
Each overlaps at length five. No disjoint product solution survives, so
there is no disjoint equal-LCM solution in the covered denominator range.

Reproduction from the workspace root:

```sh
python3 lane-20261204/a/k5_coverage_check.py \
  --out lane-20261204/a/k5-coverage-receipt.json
```

The reduced denominator is `q=(n+3)/gcd(n+3,m+3)`. Integral scales are
unbounded in the check, so the result permits arbitrary common factors of
the centers. It implies the weaker familiar box statement excluding every
`n<=10^60-3`, with no upper bound imposed on `m`. It does not give any
upper bound on a hypothetical counterexample outside that range.

