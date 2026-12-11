# Explicit square terms for exact E128 certificate leaves

Original graph/certificate method: W9061604, immutable math-work source
`cab699ae1168696a0bef6ff3be234429737df6b2`. Extension and independent review:
`sess-20261211-2255-82f0`, within its claimed alternate-heavy donor interval.

## Leaf schema

Legacy leaves remain `["r", [products, halves]]`.

An extended leaf is `["q", [products, halves, squares]]`, where each square is
`[normal, weight]`. `normal` must have exactly N integer entries, of either
sign. `weight` is a nonnegative rational. Such a term represents

`weight * (sum_i normal[i] * w[i])^2`.

Squares never enter the linear capacity inequalities, and no sign premise is
assumed for their linear form. A mixture may contain both `r` and `q` leaves.
Branch nodes retain the original closed, exhaustive >= / <= split semantics.

## Why the exact check is sufficient

The coefficient-vector checker reconstructs

`(mass w)^2/25 - sum_h mu_h * orderedEnergy(half_h)`

as nonnegative products of the true cell facets, the explicitly nonnegative
squares, and a polynomial with nonnegative coordinate-monomial coefficients.
Weights w are nonnegative, have mass one, satisfy the original independent-set
and heavy constraints, and lie in the current cell. Each half's two original
linear dual certificates verify its nonnegative pivot and capacity. All mixture
weights are positive and sum exactly to one. Consequently at least one feasible
half has ordered energy at most 1/25.

Every operation in the checker is exact integer/Fraction arithmetic. Floating
point eigenvectors and LP values never become proof premises. The separate
matrix checker independently repeats the argument using symmetric rational
matrices, including both directed copies of each graph edge.

## Commands

```sh
python verify_rlt_squares.py --certificate PACKET.json --mask 24574 \
  --heavy 1,2,3,4,5,6,7,9 --alpha 3/8
python independent_square_review.py PACKET.json
```

The first command binds the expected alpha, graph and heavy set explicitly.
The second independently fixes the claimed 13-vertex donor and reports the
packet's exact alpha. This is an exact rational certificate check, not a Lean
kernel verdict and not a proof of the registered 16-vertex root.

`build_square_verifiers.py` one directory above reproduces both verifier files
from pinned original inputs and the separately preserved r-only matrix checker.
The original `verify.py` support file is copied byte-for-byte. Manifest hashes
bind all three code files.

## Bounded validation

Both implementations accepted the legacy 11-leaf 9/25 packet and a mixed r/q
fixture containing a nonzero positive multiple of `(w1-w2)^2`. Both rejected
a negative square coefficient, a wrong normal dimension, a noninteger normal
entry, and an oversized square that makes a residual coefficient negative.
All 12 outcomes matched the expected results. See `verifier-tests.json` and
the four successful receipts. The fixture exercises the new constructor; it
does not claim an additional alpha improvement.
