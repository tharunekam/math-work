# Alternate-heavy donor interval search

Session: `sess-20261211-2255-82f0`.

The immutable starting point is W9061604's donor work at
`cab699ae1168696a0bef6ff3be234429737df6b2`. The original engine,
graph, maps, certificate and independent verifier are retained in `../inputs/`.
Their attribution is unchanged. The new work removes search restrictions,
chooses additional capacity cells, repairs fixed-width integer conversion in
rational reconstruction, and extends the certified independence interval.

## Exact scope

Use Vega16 mask **24574**, ordered original labels **1,2,3,4,5,6,7,8,9,10,11,12,14**,
with 28 undirected edges and heavy set **1,2,3,4,5,6,7,9**. Weights are arbitrary
nonnegative reals of total mass one, the heavy mass is at least one half, and
every independent set has mass at most the stated alpha. The conclusion is a
dominated nonnegative weighting of mass one half and ordered edge energy at
most **1/25**. There are no ordering, symmetry, or strictly-positive-weight
assumptions.

This is a donor support result. Bounds below **2/5** do not by themselves
discharge the unrestricted registered donor obligation, or the full Erdős128
problem. The separately generated Lean binding retains that additional
independence bound explicitly in its domain.

## Completed exact rational packets

| Alpha | Packet | Cells | Half instances | Product terms | SHA256 |
| --- | --- | ---: | ---: | ---: | --- |
| 5/14 | `alpha-5-14.json` | 2 | 15 | 165 | `a8217502594c23266b6cf87e5113d3caeda6a113bc29d1ef26a9d5e0515a05a7` |
| 9/25 | `alpha-9-25-capacity.json` | 11 | 54 | 868 | `0262938c8abfe746cb455947a5e9435e26ffd5a2a0f40d8e586df22e3af3f9f7` |
| 3/8 | `alpha-3-8-resumed.json` | 398 | 4456 | 28613 | `f72a56f0cebd24a676a379d1da3a1f0262d6be38ae07a0c6bc5560b664ad856f` |

Each completed packet passed the **unchanged original pure-Fraction verifier**.
Its adjacent `-receipt.json` is the clean checker stdout. These receipts are
exact algebraic validation, separate from the hosted Lean/kernel receipts.
The 5/14 source checkpoint is `a978d18a2919fe113ad9772cc9538ebdfa46c332`;
the 9/25 generated Lean checkpoint is `a128fbee769c16c2c270436052fd624fb724cff5`.
Consult the branch ledger and hosted receipts for current compilation status.

From the repository checkout, run, replacing the alpha and filename together:

```sh
python3 verification/erdos128/session-82f0/inputs/verify_rlt.py \
  --mask 24574 --heavy 1,2,3,4,5,6,7,9 --alpha 9/25 \
  --certificate verification/erdos128/session-82f0/search/alpha-9-25-capacity.json
```

## Proof argument

A cell consists only of the original graph inequalities and explicitly
recorded closed halfspace choices. For a subset S and pivot p outside S,
use full weights on S, weight `1/2 - w(S)` at p, and zero elsewhere. Exact
nonnegative linear combinations of the cell inequalities prove
`w(S) <= 1/2 <= w(S) + w(p)`, so this half is feasible everywhere in the cell.

For every leaf, the certificate supplies a convex mixture of such halves.
The difference between `1/25` and its mean ordered edge energy is an exact
nonnegative sum of products of nonnegative facet forms plus nonnegative
coordinate monomials. At least one half therefore has energy at most `1/25`.
Each branch includes both weak sides of its split, so boundary cases and
zero coordinates remain covered. The verifier reconstructs the graph,
independent sets, feasibility duals, energy polynomials and all 91 quadratic
coefficients independently; it does not trust floating-point LP outcomes.

## Search implementation and bounded attempts

`complete_candidates.py` loads the unchanged original definitions while
withholding their top-level driver. It removes the original 220-candidate cap
and the mean-energy cutoff of 0.11, then checks every sample-eligible half by
cell-wide linear optimization. Numerical eligibility is only search guidance;
exact capacity duals remain mandatory in the final packet.

`safe_lower_bound` converts each NumPy integer to a Python integer before
constructing a Fraction. Larger square-cut duals exposed an overflow in the
original `Fraction(np.int64)` path. The repaired helper still supplies only
candidate duals to the unchanged exact verifier.

`recursive_complete.py` favors half-capacity splits. It can fall back to
non-coordinate integer square splits, or resume exact saved leaves and split
choices through `E128_RESUME`. Reused leaves are rechecked in the complete
final tree. `E128_SPLIT_MODE=capacity-first` is the successful mode for 9/25
and 3/8. The 3/8 proof first reached a 500-node budget, then finished at 795
nodes after resuming its saved cells; a node-budget stop is not a mathematical
counterexample.

At 9/25, merely keeping the old two-cell partition did not yield a certificate.
A square-first exploratory run reached 45 reconstructed leaves before the
integer-conversion bug stopped it. The capacity-first run finished in 21 nodes
with no square splits. That successful smaller tree supersedes the incomplete
square-first attempt.

## Optional global square separation

`recursive_sos.py` is a separate extension. It adds valid integer-form squares
`(c . w)^2` directly to the quadratic relaxation, using negative eigenvectors
only to propose integer c. Squares never enter the linear feasibility rows.
Its optional `q` leaf is `[products, halves, squares]`, where each square is
`[integer_normal, nonnegative_rational_weight]`. These packets require the
separate independently reviewed square-aware verifiers. Do not send a q leaf
to the original r-only checker or silently equate the two schemas.

New larger-bound or compact-search output remains exploratory until the
complete packet passes exact validation. Lean generation and fresh kernel
replay are an additional, separate completion gate.
