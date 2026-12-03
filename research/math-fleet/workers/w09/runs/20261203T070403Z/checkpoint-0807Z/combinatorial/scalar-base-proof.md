# MO 121687: complete scalar convex-order base

**Status:** a mathematical proof of an all-parameter specialization. It is not
a proof of the full multivariate conjecture and has not been checked in Lean.
The finite arithmetic is reproduced by `scalar_base_certificate.py`, with
exact fractions in `scalar-base-receipt.json`.

Independent review: `/root/prize_recon` checked the three call formulas, both
quadratic hinge bounds, the rational lower bound on `p`, and the uniform tail
estimates. `/root` subsequently read and audited this derivation and its exact
receipt, reporting the argument clear and sound. These are mathematical peer
checks within this research run, not Lean kernel checks.

## Statement

For every integer `n >= 4`, put `r = 2n-2` and let

```
X = n U,      U ~ Binomial(r, 1/n),
Y = 2 Z + r H,
Z ~ Binomial(n-1, 1/2), H ~ Bernoulli(1/2), independently.
```

Then `X` dominates `Y` in convex order: for every convex function whose
expectations exist, `E phi(X) >= E phi(Y)`.

Equivalently, since both means are `r`, it is enough to prove the call-function
inequalities

```
E (X-t)_+ >= E (Y-t)_+       for every real threshold t.
```

Here `a_+ = max(a,0)`.

For these finite-support laws the call-function criterion is elementary:
interpolate a convex function linearly on the union of their supports. Its
successive slopes are nondecreasing, so it is an affine function plus a
nonnegative linear combination of hinges `(x-t)_+`. Equal means handle the
affine part, and the call inequalities handle every hinge.

## Why only three thresholds matter

The law of `X` is supported at multiples of `n`. On each interval between
successive such atoms, its call function is affine. The call function of `Y`
is convex, so the difference is concave on each interval and achieves its
minimum at an endpoint.

We also have `0 <= Y <= 4n-4`. For `t <= 0`, both calls are `r-t`.
For `t >= 4n`, the call of `Y` vanishes while that of `X` is nonnegative.
Thus the only nontrivial endpoint checks are `t = n, 2n, 3n`.

## Exact formulas for the left calls

Write `p = ((n-1)/n)^(2n-2)`. The binomial probabilities for `U=0,1,2`
give, after simplifying `r=2n-2`,

```
E (X-n)_+  = n-2 + n p,
E (X-2n)_+ = 4n p - 2,
E (X-3n)_+ = (9n - n/(n-1)) p - n - 2.
```

For example, use `(x-t)_+ = x-t + (t-x)_+`, and only the binomial atoms
strictly below `t` contribute to the last term.

## Bounds for the right calls

Let `W = 2Z-(n-1)`. Then `E W = 0` and `E W^2 = n-1`.
At the middle threshold the call is exact:

```
E (Y-2n)_+ = (n-3)/2 + 2^(1-n).
```

At the other two thresholds, conditioning on `H` gives

```
E (Y-n)_+  = n-3/2 + (1/2) E (W-1)_+,
E (Y-3n)_+ = (1/2) E (W-3)_+.
```

The elementary pointwise inequalities

```
(w-1)_+ <= (w+1)^2/8,
(w-3)_+ <= (w+1)^2/16
```

hold for every real `w`. On the positive branch the respective differences
are `(w-3)^2/8` and `(w-7)^2/16`; on the other branch the right sides are
nonnegative. Hence

```
E (Y-n)_+  <= n-3/2 + n/16,
E (Y-3n)_+ <= n/32.
```

## A uniform rational lower bound on p

For every positive integer `m`, the binomial theorem and
`binom(m,k)/m^k <= 1/k!` imply

```
(1+1/m)^m <= sum_{k=0}^m 1/k!
           <= 1 + 1 + 1/2 + (1/6) sum_{j>=0} (1/4)^j
           = 49/18.
```

The tail bound uses `k! >= 6 * 4^(k-3)` for `k >= 3`.
Set `m=n-1` and take the reciprocal square to obtain

```
p >= (18/49)^2 = 324/2401.
```

No numerical approximation to `e` is needed.

## All n >= 13

At `t=n`, the call gap is bounded below by

```
n(324/2401 - 1/16) - 1/2.
```

This increasing affine expression is positive at `n=13`.

At `t=2n`, the gap is bounded below by

```
(191/4802)n - 1/2 - 2^(1-n).
```

For `n>=13`, this is at least
`13*(191/4802)-1/2-1/4096`, which is positive.

At `t=3n`, use `n/(n-1) <= 2` to bound the gap below by

```
(515/2401 - 1/32)n - 2 - 648/2401.
```

Again this is an increasing affine expression and is positive at `n=13`.
All three rational endpoint margins are recorded in the arithmetic receipt.

## The finite remainder

For each `n=4,...,12`, the script evaluates the three call gaps using their
finite binomial sums as exact rational numbers. All 27 gaps are positive.
These checks, together with the preceding uniform inequalities, complete the
scalar convex-order proof for every `n>=4`.

The exclusion of `n=3` is necessary for this stronger lemma: at threshold
`t=3`, the calls are `43/27` and `13/8`, respectively, giving gap `-7/216`.
This does not disprove the original coefficient conjecture at `n=3`.

## Consequence for the original polynomial

Before cumulative substitution, the two exponent laws of the original
polynomial are `A=n*Multinomial(r;uniform)` and the Bernoulli-derived law
`B_i=r+2(C-n C_i)`. Their first-coordinate marginals are exactly `X` and `Y`.

Set one input to `z` and all other inputs to `z+u`. The coefficient of
`z^(D-k) u^k`, where `D=nr`, is

```
E binom(D-X,k) - E binom(D-Y,k).
```

Convex order is preserved by the affine map `t -> D-t`. On the integers
`0,...,D`, the sequence `binom(t,k)` has nonnegative second differences for
every `k>=2`, so its piecewise-linear interpolation is convex. The cases
`k=0,1` are constant and affine. Therefore every coefficient in this
one-low/rest-equal specialization is nonnegative for all `n>=4`.

The same argument without reflection proves the one-high/rest-equal
specialization. The unresolved step is extending these scalar comparisons to
the full ordered multivariate coefficient inequality.
