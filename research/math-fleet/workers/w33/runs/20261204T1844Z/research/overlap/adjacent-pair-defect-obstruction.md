# Positive square defect survives adjacent two-star edge optimality

## Exact finite statement

There exists a square-free spanning subgraph `G` of the six-dimensional cube
with 126 edges such that the following holds for **every ambient adjacent pair**
`{u,v}`. If `H` is a square-free cube subgraph agreeing with `G` on every edge
incident to neither `u` nor `v`, then `|E(H)| ≤ 126`.

Nevertheless `D(G) = a_0(G) − a_opp(G) = 1 > 0`, where `a_0` counts empty
coordinate squares and `a_opp` counts squares containing exactly two opposite
retained edges. In fact, this example has one empty square and no opposite-pair
square. Thus even this stronger, two-center local edge optimality cannot by
itself justify a nonpositive square-defect assumption.

The witness is `pair-variance-positive-D.json`. Its density is `126/192 = 21/32`.
Its complete square histogram is:

| Retained pattern | Count |
| --- | ---: |
| Empty | 1 |
| One edge | 20 |
| Two adjacent edges | 47 |
| Two opposite edges | 0 |
| Three edges | 172 |
| Four edges | 0 |

Its degree multiplicities are `2:1, 3:19, 4:28, 5:15, 6:1`; consequently
`Σ_v d(v)^2 = 1034`. The square identity checks as
`1034 = 2·6·126 − 2·240 + 2·1`.

## Independent verification

Run:

```text
python3 w33-research/overlap/verify_pair_local_counterexample.py
```

The checker uses only the Python standard library and imports no discovery
code. It checks the 240 coordinate squares, then all 192 ambient adjacent
pairs and all `2^11` replacements of their 11 incident cube edges: 393,216
candidates in total. Exactly 70,998 replacements are square-free. Every legal
replacement has at most 126 edges. The checker independently compares its
25-affected-square predicate with all 240 squares for every candidate.

For tied edge count the witness also maximizes `Σ_v d(v)^2` under these moves.
This latter property is recorded only to identify the search normalization.
It is **not** a minimum-variance normal form, and does not refute the proposed
minimum-variance normalization of a global extremizer.

## Scope and provenance

The discovery program is `pair_variance_search.py`, with its discovery receipt
in `pair-variance-search-receipt.json`. The independent certificate is
`pair-local-verification-receipt.json`.

This is a finite counterexample to a local implication, not a global optimum:
the known six-cube optimum is 132 edges. It is not a proof of
`Erdos86.erdos_86`, and has not yet been checked in Lean. Arbitrary replacement
around nonadjacent pairs, larger vertex sets, and variance-minimizing ties are
outside the stated result.

The definition of the square defect and its degree identity are already used
in Zhou et al., *The Extremal Number ex(Q7,C4) and Further Bounds for C4-Free
Hypercube Subgraphs*, https://arxiv.org/abs/2611.27284v2. The contribution here
is the explicit local-optimality obstruction and its independent exhaustive
verification, not a claim that the defect identity is new.
