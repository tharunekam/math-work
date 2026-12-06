# No elementary-nine linear symmetry with nontrivial fixed-host action

Conditional on the regular ternary translation model (2187,3,27), not the unrestricted registered theorem. Inputs: ../LINEAR-FIXED-PLANE-BOUND.md, ../order9-cap/ORDER9-CAP.md, and rank-two-quotient/NO-GAMMA-ZERO-HOST-COVER.md at cee73d57be76ab73aabeca4f586164bd92f9ba9e. In particular, no order-nine pointwise stabilizer of a host exists and no cyclic order-nine subgroup exists. We eliminate the remaining possibility of an elementary abelian linear group of order nine with nontrivial action on each of its invariant fixed hosts.

## Fixed hosts and the dual module

Let G=<g,h> be an elementary abelian group of order nine. Each order-three subgroup L has a three-dimensional pointwise fixed space H_L which is a vector host, by the fixed-plane bound. These four hosts are G-invariant, because G is abelian. They are pairwise distinct: if two coincide, their generating subgroups would make G a pointwise stabilizer, already excluded. Their common pairwise intersection is F=Fix(G). The 3-group has a nonzero common fixed vector, by its action on the 3^7 vectors. The intersection dimension of distinct hosts is at most one; therefore dim(F)=1. Its unique projective direction q is short because it belongs to several hosts. Each host H_L contains exactly four short directions, and H_L intersects the other three only at q. All projective directions with nontrivial stabilizer lie in these four hosts: a 3-element can fix a projective direction only pointwise (the other scalar is -1 of order two). Consequently there are exactly 1+4*3=13 shorts with nontrivial stabilizer, and the other 99 shorts must be eleven free G-orbits of size nine.

Set A=F3[x,y]/(x^3,y^3), with x acting by g-I and y by h-I, and maximal ideal m=(x,y). On the vector-space dual W of V use the transpose actions of x and y. They commute and cube to zero. The quotient W/mW is dual to ker(x) intersect ker(y) in V, so it has dimension one. Choose one lift of a basis of this quotient. The A-submodule it generates, together with mW, equals W; iteration and the nilpotence of m give that this lift generates W by itself. Thus W is A/I for an ideal I of dimension 9-7=2.

The product mI cannot be zero because the socle of A is the one-dimensional span of x^2 y^2. It cannot be I by nilpotence, so it has dimension one and m^2 I=0. Direct monomial multiplication gives ann(m^2)=span(x^2 y, x y^2, x^2 y^2). The one-dimensional mI equals the socle, and I is therefore
    I = span(x^2 y^2, a x^2 y + b x y^2),
where (a,b) runs through (1,0),(0,1),(1,1),(1,2), the four projective directions of F3^2. This exhausts the module possibilities without claiming that the four are inequivalent.

For an independent realization of V, the coefficient of x^2 y^2 in the product of two elements defines a nondegenerate bilinear pairing on A (monomials pair with their complementary exponents). It is associative with multiplication. The orthogonal complement of I is exactly ann(I): if v is orthogonal to I then it is orthogonal to every multiple r i with i in I, forcing v i=0 by nondegeneracy. Hence the dual of A/I is naturally ann(I), with multiplication by x and y giving precisely the dual actions. Explicitly the latter is the seven-dimensional subspace of A whose constant coefficient vanishes and whose coefficients v_x,v_y satisfy b v_x+a v_y=0. The group generators multiply by 1+x and 1+y.

## Exact cap obstruction ignoring the thirteen nonfree shorts

For each of the four ideals the action on the 1,093 projective directions has one singleton, sixteen three-point orbits and 116 nine-point orbits. A union of nine-point orbits can be a cap only if each chosen orbit is individually a cap. In every module there are exactly 63 individually eligible nine-point orbits.

Enumerate all 99,463 projective lines, each determined by its four projective directions p,q,p+q,p-q. Take each line once by its smallest two directions. For every triple on it, forbid the set of its distinct orbit labels. Restrict to the 63 eligible nine-point orbits, deliberately ignoring all thirteen nonfree shorts, which can only relax the problem. This gives 225 forbidden pairs and 3,774 forbidden triples (the latter count includes triples containing a forbidden pair). A valid choice of free cap orbits is exactly an independent subset of this hypergraph.

In the independent implementation, a simple increasing-index DFS visits all subsets subject only to the current independent-set constraints and the cardinality upper bound. For a selected vertex, discard its pair conflicts and every triple conflict with another already selected vertex. Branch over every remaining possible next vertex; prune only if the number of already chosen plus all remaining vertices cannot exceed the known maximum. It determines the exact maximum **nine** for each of the four ideals, and expands a 81-direction witness in every module to recheck all point pairs. In particular no module can supply the eleven free cap orbits required by the geometry, even before requiring compatibility with the thirteen nonfree shorts.

A separate implementation explicitly transposes the multiplication matrices on the seven-dimensional quotient A/I, instead of using the annihilator pairing; it generates every forbidden triple from projective point pairs and excludes target eleven using an additional greedy conflict-clique upper bound. It independently returns false for all four modules without any infinity restrictions. Both calculations are finite, deterministic and have no timeout or arbitrary search cutoff.

## Reproduction

Self-contained independent source nonpointwise-independent.cpp is at commit 9bc1741e4f2d035492f1f460d1c63cdd93f9f0b1, Git blob a477cb47cf2f0784a9b885dbc8bf20e23e3d1582 (read back byte-for-byte matching the executed file), SHA-256 2e3a33c5d3a60e19c896bf130dfe7fa02067acde5310e1b3c95410cc47384d10.

    g++ -O3 -march=native -std=c++17 nonpointwise-independent.cpp -o nonpointwise-independent
    ./nonpointwise-independent

g++ (Debian 14.2.0-19) 14.2.0, exit zero. Exact stdout:
    I 1,0 points 1093 lines 99463 admissible free 63 pairs 225 triples 3774 maximum 9 nodes 274793 expanded witness 81
    I 0,1 points 1093 lines 99463 admissible free 63 pairs 225 triples 3774 maximum 9 nodes 293479 expanded witness 81
    I 1,1 points 1093 lines 99463 admissible free 63 pairs 225 triples 3774 maximum 9 nodes 275133 expanded witness 81
    I 1,2 points 1093 lines 99463 admissible free 63 pairs 225 triples 3774 maximum 9 nodes 274004 expanded witness 81

Separate quotient-matrix implementation nonpointwise-relax.cpp, SHA-256 f46ef42c84850cf142873ecf8bc88ca0193170aeb8cfd928fa105c9bc76a6450, executed exit zero; the four searches without nonfree shorts return false after respectively 135,189, 118,335, 118,362 and 115,887 DFS nodes. The first implementation also checked all 81 allowed fixed-host short configurations for each ideal, but this is unnecessary for the stronger relaxed exclusion.

## Consequence

All order-nine linear subgroups are now excluded: cyclic order nine by ORDER9-CAP.md, elementary nine fixing a host pointwise by the completed four-normal-form analysis (including the new fixed-host obstruction), and elementary nine not fixing a host pointwise by the present result. Since the linear automorphism group is a 3-group of order dividing 27, it follows that its order divides **three**. Only the identity and possibly a cyclic order-three group with one of the two earlier Jordan types remain. This is not a contradiction for an asymmetric translation model, nor does it settle the nontranslation or other-parameter cases. No exact root proof, Lean-kernel verdict, upstream PR or reservation change is claimed.
