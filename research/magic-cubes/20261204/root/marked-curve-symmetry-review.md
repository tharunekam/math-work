# Review of the rational automorphism obstruction

The cover in `algebra3/branch_symmetry.md` has radicands b/v,
(1−b)/(1−v), and (b−v)/e, with v not 0 or 1 and e nonzero. Their valuations
at the three distinct finite branch points prove independence modulo cubes.
It is therefore a connected generalized Fermat curve of type (3,3), of
degree 27 over the b-line and genus 10.

The external input was checked in the original paper: Hidalgo,
Kontogeorgis, Leyton-Álvarez and Paramantzoglou, *Automorphisms of Generalized
Fermat curves*, Theorem 3 and its following exact sequence:
https://arxiv.org/html/1409.3063v2 . In characteristic zero and for
(k−1)(n−1)>2, the generalized Fermat deck group is unique. Hence every
automorphism descends to a branch-set permutation of the quotient line.
The present values k=n=3 meet this hypothesis.

Write u=[v], w=[1−v], d=[e] in Q×/Q×³. A nonbranch rational point implies
d≠u,w: otherwise two nonzero rational cubes would differ by 1, contradicting
Fermat's theorem for exponent three. The three nonidentity Klein-four maps
have the following image cube classes:

| Image b′ | [b′] | [1−b′] |
|---|---|---|
| v/b | 0 | d−u |
| (b−v)/(b−1) | d−w | 0 |
| v(b−1)/(b−v) | u+w−d | u+w−d |

Requiring these to equal u,w forces respectively d=w, d=u, or d=u=w,
contradicting the preceding exclusions. For a rational nonharmonic v, these
are all nonidentity permutations induced by a fractional linear map. The
equianharmonic parameters are nonrational. At the harmonic parameters
v=−1,1/2,2 the first two cube equations reduce to the classical equation
U³+V³=2W³; its only nonzero normalized rational solution is U=V=W,
so the resulting point is a branch point. Thus they give no nonbranch
exception.

A rational automorphism with identity base map is a deck transformation.
The fiber over any nonbranch rational b-value has at most one rational point,
by uniqueness of rational cube roots. Such an automorphism fixes the given
rational point; the deck action is free there, forcing the identity. This
justifies the full rational automorphism conclusion. The same class calculation
also justifies the statement about rational isomorphisms with a different
e-class at fixed v, because the contradiction uses only the first two
target-coordinate classes.

This excludes an automorphism-based way of generating another rational column.
It does not classify rational points, residual correspondences, or complete
cube grids. No Lean root acceptance is implied.
