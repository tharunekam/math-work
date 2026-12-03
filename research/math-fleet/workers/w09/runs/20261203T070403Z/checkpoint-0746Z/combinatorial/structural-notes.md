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
