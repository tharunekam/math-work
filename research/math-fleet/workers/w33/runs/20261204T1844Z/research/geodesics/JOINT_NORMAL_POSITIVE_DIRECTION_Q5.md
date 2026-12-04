# A positive directional defect survives both local normalizations

There is a square-free graph H on Q5 with 54 of its 80 ambient edges
such that every single-star replacement and every full-coordinate
replacement is lexicographically no better in
`(edge count, -degree energy)`, yet its direction-zero term is positive:

\[
(Q_0,Q_1,Q_2,Q_3,Q_4)=(2,0,-4,-4,-2).
\]

Here `Q_i=2D_i`, where D_i counts empty faces involving i minus opposite
two-edge faces involving i. The graph's total defect is **negative**:

\[
D=-2,\qquad \sum_iQ_i=-8=4D.
\]

Thus the example refutes individual nonpositivity even after imposing
both exact local normal forms. It does not refute a summed defect bound,
an asymptotic subquadratic-defect statement, or the original problem.
No global edge extremality is asserted.

## Exact graph counts

The complete edge set is `joint-flow-milp-q5-positive-Q0.json`. Its
degree histogram is `2:2, 3:16, 4:14`, giving degree energy

\[
2\cdot2^2+16\cdot3^2+14\cdot4^2=376.
\]

Of the 80 coordinate faces, one is empty, three have one retained edge,
twelve have two adjacent edges, three have two opposite edges, and
sixty-one have three edges. No face is full. This gives D=1-3=-2.

The discovery model imposed the exact weighted-flow directional
optimality certificates in `JOINT_NORMAL_FORM_FLOW_ENCODING.md`, the
previously audited single-star constraints, strict above-half density,
and `Q_0>=2`. The 30-second Q5 solver run returned a feasible incumbent
at its time limit; its objective bound was not used as a proof.

## Independent complete verification

`verify_joint_normal_witness.py` imports no search, star-link, flow,
or MILP implementation. It reconstructed all 1,024 stars and checked all
80 faces of each replacement directly. Of these, 471 were legal and
42 matched the original lexicographic objective; none improved it.

For each of the five directions, it independently tested all 65,536
subsets of the 16 edge sites and cross-checked the result by enumerating
256 subsets of the opposite site parity class. Thus 327,680 full
direction choices were tested. In every direction the maximum final
edge count was 54 and the minimum degree energy at that count was 376.
The numbers of equal-objective completions were `(1,2,2,1,1)`.

The direct receipt is `joint-flow-milp-q5-positive-Q0-direct-receipt.json`.
This is an independently verified finite counterexample to the stated
intermediate implication, not a Lean theorem or a global density result.

## Earlier targeted negative search, for context

Before this exact-model witness, a separate fixed 79-task search used
the tertiary objective `(edges,-energy,Q_target)` on selected Q5--Q8
starting graphs. None of those runs finished with a positive target.
The present example demonstrates why that bounded failure could not be
interpreted as a universal exclusion. The exact edge and energy
objectives were never sacrificed for a tertiary improvement.
