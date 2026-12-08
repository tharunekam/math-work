# Global wedge capacity for a near-terminal split distance

This is independent evidence following 08fe55459f426842c767f4e77dd171627e75d1b9. No foreground edit or canonical filing.

Let D>0 be a squared distance in a finite planar configuration with n sites and m(D) unordered pairs. Let P be any set of positive squared chord labels containing the labels of every pair of distinct D-neighbors at every center. Let m(W) denote multiplicity, extended by zero off the realized palette. A chord {A,B} has at most two D-centers: intersections of the two circles of radius sqrt(D). If it has two centers C,F, the perpendicular bisector symmetry gives a rhombus and |A-B|²+|C-F|²=4D. The map taking the doubly centered chord {A,B} to {C,F} is an involution on the doubly centered chords, exchanging W with 4D-W. In particular both are in P. For each W, its doubly centered chords number at most min(m(W),m(4D-W)) if its complement is in P, otherwise zero. This also holds for a self-complement, although near-terminal split grades exclude W=2D.

Define

B(D,P)=sum_{W in P} [m(W)+1_{4D-W in P} min(m(W),m(4D-W))].

Double counting wedges, sum_v choose(deg_D(v),2) <= B(D,P). Since choose(d,2)>=d-1 for every nonnegative integer d and the degree sum is 2m(D), we obtain

2m(D) <= n+B(D,P).

This is a global bound rather than a maximum degree bound. If B<=n, D is rare; if D has positive normalized grade, it is distinct from the previously established grade-zero rare distance. For k>=K-1 choose P from all compatible distinct split tags (previous mod256 identity). Their chord grades k-delta<k, so P excludes 2D whose grade is k+1. The global bound holds in any actual planar set with a valid palette P, even without a split chart. It does not prove all configurations have such a palette with B<=n.

The native source formalizes the geometric complement identity and integer pointwise wedge inequality; full Finset wedge/double-chord injection and physical split transfer are ordinary proof only at this checkpoint. Replay checks actual center counts, involution, complementary multiplicity budgets, and both degree bounds in the unchanged 13,289-case sample.

Observed result: {"configurations":13289,"normChecks":1574956,"nearTerminalLabels":27630,"actualWedges":14819,"actualDoubleChords":684,"complementChecks":684,"triangleCertificates":13023,"wedgeCertificates":13203,"unionCertificates":13234,"newBeyondTriangle":211,"strictWedgeBoundImprovements":7135,"failures":0}.

This sample compares the original mod256 triple bound (not the union of all earlier criteria). No claim of unrestricted proof.
