# Two-center rational Gram-flow criterion

Research only. Here the exact norm-polynomial decoder is assumed (as in INTERACTING-MAPS.md). This characterizes a linear space of possible differences of Gram matrices; it is not a count of realized norm labels.

Let Q_i=X^2-2c_i X+d_i with distinct real anchors and no shared roots, and exactly two distinct centers c_i. If local digit norms agree, two words have equal polynomial norms precisely when their off-diagonal dot-product differences h_ij obey sum_{i<j} h_ij/(Q_i Q_j)=0. Put e=c_j-c_i, f=d_j-d_i, R_ij=f^2-4 c_i e f+4 e^2 d_i=Res(Q_i,Q_j), which is nonzero and symmetric. For e nonzero,

1/(Q_i Q_j) = ((2e X+f-4c_i e)/R_ij)/Q_i
             + ((-2e X+4c_j e-f)/R_ij)/Q_j.

For e=0 this becomes (1/Q_i-1/Q_j)/f, with f nonzero. The identity is verified by multiplying by Q_i Q_j and matching coefficients. The same displayed formula works when e=0 because R=f^2.

Partial fractions are unique: a sum of linear numerators over the disjoint Q_i vanishes only when each numerator vanishes, by evaluation at both roots of each Q_i. Divide the indices into groups I,J of sizes a,b with the two centers. Orient cross edges from I to J; set X_ij=h_ij/R_ij. The coefficients of X in the partial fractions vanish exactly when X has zero row and column sums. This is a necessary condition on actual scalar mergers; when one group is a singleton it forces all cross h_ij=0.

Conversely, every cross array with zero row and column sums can be completed to a linear norm relation. Indeed the total constant residual from cross edges in group I is sum X_ij(d_j-d_i-4c_I(c_J-c_I))=0, by both margins; similarly in J. Within a group, a same-center edge supplies arbitrary opposite constant residues at its endpoints (divide by d_j-d_i, which is nonzero). Use any spanning tree to cancel the prescribed residuals. The kernel of this weighted incidence map is the ordinary cycle space, of dimension (a-1)(a-2)/2 for the complete group I, and similarly for J. Thus the full linear Gram-relation dimension is

(a-1)(b-1)+(a-1)(a-2)/2+(b-1)(b-2)/2 = (a+b-2)(a+b-3)/2.

This is over Q when anchors are rational, or over R otherwise. It does not imply every such array is a difference of two rank-at-most-two positive semidefinite Gram matrices with admissible integer digits. The actual realizability constraint is essential.

For a=b=2 the linear kernel has dimension one; cross arrays are multiples of the alternating rectangle. For the actual four-target two-map seed, each of the six unordered target comparisons has cross array either zero or ±[[448,-448],[-448,448]]. Four are nonzero and the other two are conjugate Gram coincidences. Hence the seed realizes the complete one-dimensional linear collision direction, not just a formal kernel vector.

The exact SymPy replay flow.py independently expands the polynomial relation matrix and the partial-fraction matrix, verifies their nullspaces agree and verifies every partial-fraction identity. It covers 25 group-size cases (a,b=1..5) and the explicit seed, and all six actual target comparisons. An initial n=2 empty-product expression was an integer rather than a SymPy expression; fixed by sp.expand before coefficient extraction. The saved output is from the corrected successful run. Same-worker review; ordinary theorem not Lean-formalized. This criterion directs future work toward genuinely realized alternating weighted Gram flows for growing masks, not extrapolation of formal dimension into palette savings.
