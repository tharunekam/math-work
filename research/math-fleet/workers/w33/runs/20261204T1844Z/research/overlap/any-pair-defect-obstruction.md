# Positive defect survives replacement around any two vertices

This strengthens `adjacent-pair-defect-obstruction.md`, using the same exact
126-edge witness `pair-variance-positive-D.json`.

## Exact statement

There exists a square-free graph `G ⊆ Q6`, with `e(G)=126` and
`D(G)=a_0(G)−a_opp(G)=1`, such that for every set `U` of at most two vertices
and every square-free `H ⊆ Q6`:

> If `H` and `G` agree on every ambient edge with both endpoints outside `U`,
> then `e(H) ≤ e(G)`.

The statement includes arbitrary, nonadjacent choices of the two vertices.
A one-vertex replacement is included by adjoining any other vertex to `U`;
the zero-vertex case is immediate.

## Direct verification

```text
python3 w33-research/overlap/verify_any_pair_local_counterexample.py
```

The independent standard-library checker inspects all 2,016 unordered vertex
pairs and all replacements that could increase the edge count. There are
988,116 such candidates. Each contains one of the 240 explicitly enumerated
coordinate squares. Replacements with no more local edges cannot increase
the total edge count, because edges outside the two stars are fixed.

| Hamming distance of centers | Pairs | Higher-count candidates |
| ---: | ---: | ---: |
| 1 | 192 | 45,281 |
| 2 | 480 | 254,758 |
| 3 | 640 | 332,231 |
| 4 | 480 | 236,689 |
| 5 | 192 | 104,815 |
| 6 | 32 | 14,342 |

Every candidate is checked directly against the full square list. Thus this
certificate does not depend on a solver, the discovery algorithm, or the
separate adjacent-pair certificate. The output receipt is
`any-pair-local-verification-receipt.json`.

## Limits

This disproves the implication from two-vertex edge optimality to `D≤0`.
It establishes neither a minimum-variance tie normalization nor global
extremality: the six-cube has a 132-edge square-free construction. It does
not settle `Erdos86.erdos_86`, and no Lean certificate for this exact
finite witness is claimed here.
