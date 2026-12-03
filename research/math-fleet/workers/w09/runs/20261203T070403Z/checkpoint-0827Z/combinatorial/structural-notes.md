# MO 121687: combinatorial investigation

Status: exploratory; no proof or disproof of the full conjecture.

Ownership: root run `w09-20261203-2e5e7e862e5e-new-math`, worker generation 13,
target generation 1. This directory contains only the assigned combinatorial
subtask. Coordination, commits, and publication are owned by the root agent.

The exact target is `OMA.S_mo_121687.main` in
`statements/mo-121687.lean`. Put `r = 2n - 2` and `D = nr`.

## Exponent laws

Before the cumulative substitution, the first polynomial is the probability
generating polynomial of the exponent vector

```
A = n K,       K ~ Multinomial(r; 1/n, ..., 1/n).
```

For independent Bernoulli(1/2) variables `C_i`, let `C = sum_i C_i`.
The second polynomial is the probability generating polynomial of

```
B_i = r + 2(C - n C_i).
```

Here `C_i = 1` selects the complementary-product summand in factor `i`.
All exponents are nonnegative integers and both laws have total degree `D`.
Both laws are invariant under permutation of coordinates.

Equivalently, for independent signs `sigma_i = 1 - 2 C_i`,

```
B / n = (r/n) * 1 + sigma - mean(sigma) * 1.
```

## Exact ordered-suffix coefficient identity

For a fixed exponent vector `alpha` of total degree `D` and a target monomial
`y^m` of the same total degree, put

```
T_j = sum_{i >= j} alpha_i,
M_{j+1} = sum_{k > j} m_k.
```

Then

```
[y^m] product_i (y_1 + ... + y_i)^(alpha_i)
  = product_{j=2}^n binom(T_j - M_{j+1}, m_j),
```

where a factor is zero if its upper argument is less than its lower argument.
One proof labels all `D` slots in the product. Allocate slots to colors in
decreasing order. Color `j` is allowed precisely in factors with index at least
`j`. All previously allocated colors have larger index, so their slots lie in
that eligible set; there remain exactly `T_j - M_{j+1}` eligible slots. After
colors `n, ..., 2` are allocated, all remaining slots receive color `1`.

Consequently, the target is an expectation comparison for these products of
shifted binomial coefficients under `A` and `B`.

The search subtask independently derived this identity and owns the exact
dynamic-programming evaluator. It is not duplicated here.

## A direct majorization coupling is impossible

Consider `n = 3`, hence `r = 4`. The sorted exponent partitions of `A`, with
their probabilities, are:

| Partition | Probability |
| --- | ---: |
| `(12, 0, 0)` | `1/27` |
| `(9, 3, 0)` | `8/27` |
| `(6, 6, 0)` | `2/9` |
| `(6, 3, 3)` | `4/9` |

The sorted exponent partitions of `B` are:

| Partition | Probability |
| --- | ---: |
| `(4, 4, 4)` | `1/4` |
| `(6, 6, 0)` | `3/8` |
| `(8, 2, 2)` | `3/8` |

Only the first two `A` partitions majorize `(8, 2, 2)`: the other two have
largest coordinate `6 < 8`. Their total probability is `1/3 < 3/8`.
Therefore no coupling can have `A` majorize `B` almost surely. This rules out
that specific stochastic-Muirhead proof strategy, not the conjecture itself.

## Possible stronger comparison, not established

The centered multinomial law is

```
K - (r/n) * 1 = sum_{t=1}^r (e_{U_t} - (1/n)*1),
```

with independent uniform indices `U_t`. The competing centered law is the
orthogonal projection of a vector of independent signs onto the sum-zero
hyperplane. It is conceivable that a suitable convex or factorial-moment
comparison exists. Neither such a comparison nor the required convexity of
the symmetrized coefficient kernel has been proved.

## Convexity obstruction for the symmetrized coefficient kernel

For `n=3`, total degree `12`, and target `m=(1,4,7)`, take the labeled
permutation sum of the fixed-exponent coefficient kernel. Its values are:

```
alpha = (0,6,6): 0,
beta  = (2,2,8): 0,
(alpha+beta)/2 = (1,4,7): 1.
```

The first zero follows because no coordinate can supply seven copies of the
last variable. The second follows because every factor has exponent at least
two, whereas the first variable has total degree one. At the midpoint the
ascending ordering contributes exactly one and every other ordering vanishes.
Thus ordinary convexity fails. `convexity_probe.py` reproduces these exact
integers. Convex order of the full exponent vectors, even if available, would
therefore not directly establish the coefficient comparison.

## A precise, still unproved multivariate bridge lemma

For every `n>=4`, let `T^A_j` and `T^B_j` be the suffix totals of the two
exponent laws above. The following statement would imply the full coefficient
conjecture for `n>=4`:

```
For every subset J of {2,...,n} and every integer threshold a_j >= 0,
  E product_{j in J} (T^A_j-a_j)_+
    >= E product_{j in J} (T^B_j-a_j)_+.
```

This is a product-stop-loss comparison. It has NOT been proved. The reduction
from it to coefficients is rigorous: for integer `t>=0`, `a>=0`, and `m>=2`,

```
binom(t-a,m)
 = sum_{k=a+m-1}^{D-1} binom(k-a-1,m-2) * (t-k)_+
```

whenever `t<=D`, with the binomial expression extended by zero below its
feasible range. For `m=1`, it is simply `(t-a)_+`. Expand each nontrivial
factor in the ordered-suffix coefficient identity in this nonnegative hinge
basis, then apply the conjectural product comparison term by term. Factors
with `m_j=0` can be omitted: feasibility of later nonzero factors automatically
gives `T_j>=M_{j+1}`.

The stronger lemma cannot include `n=3`: for a one-coordinate suffix and
threshold `3`, the two calls are `43/27` and `13/8`, with gap `-7/216`.
The original `n=3` coefficient conjecture is nevertheless true by its finite
expansion; the stronger lemma need not hold there.

Evidence and its exact limits:

* An exact-integer scan checked all scalar suffix call inequalities for
  `n=4,...,30` without finding a failure. This finite scan is not a proof for
  arbitrary suffix length or arbitrary `n`.
* `stoploss_probe.py` exhaustively explored the full hinge threshold grid at
  `n=4`, including omitted coordinates, and sampled 10,000 tests each at
  `n=5,6,7`, without finding a failure. These joint probes use floating point
  to locate failures; a located failure would be recertified exactly. Because
  none was found, they are exploratory numerical evidence, not exact
  certificates of the stronger lemma.
* No further joint random tests are needed before obtaining a structural
  argument. The root has requested a fresh specialist on the unresolved
  multivariate comparison.

## Completed scalar base, separate from the unresolved bridge

`scalar-base-proof.md` proves convex order for the one-coordinate marginals
for every `n>=4`, using three call thresholds, an elementary rational bound,
and 27 exact finite checks. Its consequences are coefficient positivity for
both the one-low/rest-equal and one-high/rest-equal specializations for every
`n>=4`. The proof was independently audited by `/root/prize_recon` and
`/root`. `scalar_base_certificate.py` generates `scalar-base-receipt.json`.
Neither the scalar proof nor any other file here is a Lean checker receipt.

For formalization, the scalar argument can be stated entirely as inequalities
between finite binomial sums. It does not require introducing a probability
measure or invoking a general convex-order library.
