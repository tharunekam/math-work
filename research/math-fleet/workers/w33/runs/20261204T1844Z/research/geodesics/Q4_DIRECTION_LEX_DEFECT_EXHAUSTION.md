# Exact finite Q4 boundary for full-direction lexicographic optimality

Two independent exhaustive integer enumerations establish the following
finite statement: every square-free Q4 subgraph that is
maximum-cardinality/minimum-degree-energy under replacement of every
individual full coordinate direction satisfies `D<=0`.

This does not extend the conclusion to dimension five or higher. It
also does not imply that each individual directional contribution is
nonpositive. A 21-edge Q4 counterexample to that finer assertion
survives both full-direction and single-star lexicographic normality.

## 1. Why a normalized empty face covers all possible counterexamples

Write `D=a_0-a_(2o)`. If D is positive, at least one face is empty.
Translate and permute coordinates so that this is the face at the
origin in axes 0 and 1. For a positive individual term `Q_i=2D_i`,
choose an empty face involving the positive axis and label that axis
0 and the other axis 1. These symmetries preserve all tested optimality
conditions.

There are 32 ambient edges in Q4. Each direction link is a bipartite
subgraph of Q3, so one of the two canonical site parity classes gives
four legal edges in that direction. Full-direction cardinality optimality
therefore forces at least 16 total edges. Restricting the enumeration to
that threshold does not exclude a possible direction-normal graph.

## 2. First exhaustive method: two Q3 facets

`exhaust_q4_joint_normal.cpp` enumerates all 2,902 square-free Q3 graphs.
Exactly 240 have the chosen normalized empty face. These are the possible
lower Q3 facets; the upper facet is arbitrary among the 2,902. Thus
696,480 ordered facet pairs are considered.

For each pair A,B, their common edge set is the link graph for the
fourth direction. The program enumerates every independent site set of
maximum cardinality and retains every completion minimizing energy at
that cardinality. For a vertical set S of size k the energy is

\[
E(A)+E(B)+2\sum_{v\in S}(d_A(v)+d_B(v)+1).
\]

There are 570,844 resulting vertical-lex-optimal completions with at
least 16 edges. Of these, 2,020 have positive D before testing the
other directions, and 68,036 have positive Q0. Checking the three
remaining directions leaves **zero** positive-D and **four** positive-Q0
graphs in the normalized orientation. All four also pass the single-star
lexicographic tests.

## 3. Independent exhaustive method: direct edge recursion

`exhaust_q4_joint_direct.cpp` uses no facet splitting, link graph,
maximum-independent-set calculation, or shared enumeration routine.
It recurses directly over the 28 ambient edges outside the fixed empty
face. A branch is discarded only when adding its edge creates a full
square or its remaining edge budget cannot reach 16. It enumerates
8,947,264 square-free graphs meeting the threshold.

Of these, 1,908 are edge-saturated: every remaining ambient edge has
a three-edge face blocker. Edge saturation is necessary for whole-
direction optimality because adding one legal edge is a full-direction
replacement. Exactly 700 saturated candidates have positive D or Q0.

For each such candidate, every potentially better subset of each
direction's eight edges is rebuilt and its squares and total degree
energy checked directly. For surviving candidates the same direct
reconstruction is performed for all vertex stars. This independent
enumeration obtains identical target counts: zero positive D after
direction normality, four positive Q0 after direction normality, and
the same four after both conditions.

The four oriented edge masks are

```
3946241900, 2067193708, 3873128300, 1994080108
```

They are counts in the fixed normalized orientation, not four asserted
isomorphism types. The mask encoding visits lower edge endpoints in
increasing integer order and then coordinates in increasing order.

## 4. Compact witness under both normal forms

Mask 1994080108 gives the explicit graph in
`q4-joint-normal-positive-Q0.json`. It has 21 edges, degree histogram
`2:6, 3:10`, and degree energy 114. Its 24 faces consist of one empty,
two with two adjacent retained edges, four with two opposite retained
edges, and seventeen with three retained edges. Hence

\[
D=1-4=-3,
\qquad(Q_0,Q_1,Q_2,Q_3)=(2,-6,-4,-4).
\]

The independent Python verifier rebuilt all 256 vertex-star changes
and all 1,024 full-direction choices. It found no lexicographic
improvement. For each of the four directions the maximum final edge
count was 21 and the minimum energy at that count was 114. This small
example is distinct from the earlier one-direction-only Q4 example
of energy 118.

## 5. Exact limits of the larger-dimension searches

The separate positive-total-D MILP used the exact joint-normal flow
and star encoding, a fixed empty face, and strict above-half edge count.
Its Q5 run timed out at 45 seconds with no incumbent. Its Q6 run had a
60-second configured limit and finished after 61.9 seconds with no
incumbent. Neither run rules out a graph in its dimension. The Q4
conclusion above relies on independent complete enumeration, not those
timeouts. No unrestricted or asymptotic defect claim follows.
