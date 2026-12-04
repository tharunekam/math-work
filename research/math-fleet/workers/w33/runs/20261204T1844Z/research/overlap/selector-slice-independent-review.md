# Independent review of the selector-slice curvature example

The example in `../geodesics/CURVATURE_SELECTOR_OBSTRUCTION.md` checks
exactly. This is a review of that construction, not a new-construction
or novelty claim, and not a Lean certificate.

Let `n=d+1>=3`. In slice zero retain positive edges of
`F_i(x)=(-1)^(sum_(k!=i)x_k)`, and in slice one those of
`O_i(x)=(-1)^(sum_(k<i)x_k)`. Give the selector edge at x sign
`Z(x)=(-1)^|x|`.

All signs are invariant under their own edge flip, so the graph is
undirected. Flat-slice faces have two adjacent positive edges; odd-slice
faces have odd sign product. Every mixed face has exactly one positive
selector edge. Hence no coordinate square is full, and the graph is
square-free.

The edge counts are respectively `d 2^(d-2)`, `(d+1)2^(d-2)`, and
`2^(d-1)` in the flat slice, odd slice, and selector direction. Thus

\[
e=(2n+1)2^{n-3},\qquad \rho=\frac12+\frac1{4n}.
\]

For two base directions, half the faces are flat and half odd, so
`q_ij=1/2`. For the selector and base direction i, the face product is

\[
Z(x)Z(x+e_i)F_i(x)O_i(x)
 =-(-1)^{\sum_{k>i}x_k}.
\]

This is balanced unless i is the last base coordinate; for that one
pair it is constantly -1. Therefore, averaging over all coordinate
pairs,

\[
\theta=\frac12-\frac1{n(n-1)},
\qquad
\chi=\frac14-\frac1{2n(n-1)}.
\]

The unconditioned curvature variance tends to its maximum 1/4, even
though density approaches half from above. Fixing the selector gives
two subcubes with internal chi exactly zero and piece-label entropy
one bit. This verifies the stated distinction between unconditioned
and conditional curvature.

The example is not globally edge-optimal: the canonical odd graph on
Q_n has `(n+1)2^(n-2)` edges, larger by `2^(n-3)`. No star or direction
normalization property is used or inferred here.

The separate checker `selector-slice-independent-check.py` implements
the signs directly at both edge endpoints, scans every rooted face,
checks both conditional slices, and independently tests all vertex
pairs by common neighbors for n=3,...,10. Its exact rational counts
agree with the formulas above. The result is recorded in
`selector-slice-independent-receipt.json`.
