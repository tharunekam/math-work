# Exact reflection reduction for the D2 donor

Session: `sess-20261214-0605-46fb`.

This is a source candidate awaiting strict Lean compilation, exact-type checks,
named-axiom audit and independent kernel replay. No Lean acceptance is claimed
by this note.

The unchanged interface is `W9061604VegaDonors.SparseOn true (ImageRegion 2)`
from immutable original input `cab699ae1168696a0bef6ff3be234429737df6b2`.
The graph retains Vega16 labels 0 through 12 and 14. The original donor's
`Fin 14` index 13 denotes original Vega16 label 14.

## Finite permutation

The source uses the fourteen-index reflection

`[5,4,3,2,1,0,7,6,12,11,10,9,8,13]`.

The finite lemmas independently decide involutivity, exact adjacency
preservation, the original selected mask 255, and the original occupied mask
16383. They do not replace either donor definition with a surrogate graph.
The reflection swaps indices 0 and 5. It preserves the original core 0 through
7 and hence its strict heavy-mass condition for arbitrary weights.

## Main statement

```lean
theorem E128Session46fb.Reflection.sparse_of_oriented :
    W9061604VegaDonors.SparseOn true
      (fun w => W9061604VegaDonors.ImageRegion (2 : Fin 4) w ∧ w 5 ≤ w 0) →
      W9061604VegaDonors.SparseOn true
        (W9061604VegaDonors.ImageRegion (2 : Fin 4))
```

For a weighting already satisfying the orientation, apply the premise.
Otherwise use `wr i = w (rho i)`. The involution reindexes total mass and
independent-set mass exactly. Adjacency preservation transports the universal
independence hypothesis and leaves the ordered edge energy unchanged.
The original heavy and zero-off-image conditions transport exactly. The
reflected weighting has `wr 5 ≤ wr 0`. Reflect the dominated half obtained
from the oriented premise back to obtain a half dominated by the original
weighting, with the identical mass and ordered energy bound.

There is no requirement that the original weights be reflection invariant.
There is no remaining orientation premise in the full donor conclusion.
There is only one chosen orientation: imposing a second unrelated pair order
would need a separate justification and is not established here.

The oriented sparse-half theorem is still an explicit mathematical premise.
This reduction alone does not prove D2 or the registered Erdős 128 target.

## Public theorem names for the source-bound audit

- `E128Session46fb.Reflection.rho_involutive`
- `E128Session46fb.Reflection.rho_edges`
- `E128Session46fb.Reflection.rho_selected`
- `E128Session46fb.Reflection.rho_occupied`
- `E128Session46fb.Reflection.rho_zero`
- `E128Session46fb.Reflection.rho_five`
- `E128Session46fb.Reflection.sum_rho`
- `E128Session46fb.Reflection.heavy_rho`
- `E128Session46fb.Reflection.imageRegion_rho`
- `E128Session46fb.Reflection.independent_bound_rho`
- `E128Session46fb.Reflection.edge_rho`
- `E128Session46fb.Reflection.sparse_of_oriented`

The mathematical and interface credit remains with W9061604, W160, W17 and
the original graph and reduction contributors. This session supplies only
the explicit reflection reduction and its verification.

## Rejected simplification: halves restricted to two colour classes

A separate exact-rational test rejects the proposed restriction to taking one
entire class of a proper three-colouring and filling the remainder greedily
from one other class. The donor has six proper three-colourings up to colour
permutation. In original Vega16 labels, their classes are:

1. `{0,1,2,9,12}`, `{3,4,5,8,10}`, `{6,7,11,14}`.
2. `{0,1,2,10,12}`, `{3,4,5,8,11}`, `{6,7,9,14}`.
3. `{0,1,2,10,12}`, `{3,4,5,8}`, `{6,7,9,11,14}`.
4. `{0,1,2,12}`, `{3,4,5,8,10}`, `{6,7,9,11,14}`.
5. `{0,1,2,9,12}`, `{3,4,8,10}`, `{5,6,7,11,14}`.
6. `{0,6,7,9,14}`, `{3,4,5,8,11}`, `{1,2,10,12}`.

In the original `Fin 14` order, consider the rational weight vector

```text
[99/2000, 67/500, 0, 67/500, 23/1600, 297/8000, 67/500,
 1/500, 33/250, 33/2000, 33/500, 33/2000, 33/250, 33/250].
```

It is nonnegative, has total mass 1, core mass `101/200 > 1/2`, maximum
independent-set mass exactly `2/5`, and satisfies the chosen orientation
`w 5 ≤ w 0`. For every one of the 36 ordered pairs of colour classes, fill
the second class in increasing order of its weighted adjacency to the fully
selected first class. That is the energy-minimizing fill within those two
classes, because each class is independent and the remaining cost is linear.
The minimum over all 36 choices is exactly `20889/500000 = 0.041778`, greater
than `1/25`. All 21 maximal independent sets and all 36 greedy costs were
checked with Python `fractions.Fraction` arithmetic; this is an exact finite
rejection of the proposed selector restriction, not Lean acceptance.

The full donor theorem is not contradicted. For the same weighting, the
dominated half

```text
[17/500, 67/500, 0, 67/500, 0, 0, 0, 0, 0, 0, 33/500, 0, 0, 33/250]
```

has mass `1/2` and ordered edge energy `3317/125000 = 0.026536 < 1/25`.
Keep the unrestricted selector family in the mathematical certificate search.
The rejected numerical strategy does not change the reflection source or its
exact statement.
