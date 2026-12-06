# Maximal tight-block contraction of signed Hall cores

Generation 17. This extends SideSelectiveCore.md beyond the hypothesis that the connected components of the unsplit incidence hypergraph are tight. It does not resolve the Ramsey asymptotic.

## Setting

Let U be a finite nonempty independent outside set, A the unsplit blocker labels, B the mixed split blocker labels. A and B are disjoint and |A|+|B|=|U|-1. For each c in A let T_c be its nonempty trace on U. For c in B let its two nonempty permitted sides be its disjoint sign traces. Assume the unsplit family by itself has strict Hall expansion: every nonempty J subset A has |union T_c| >= |J|+1. If this assumption fails, the full signed core cannot be minimal by the side-selective criterion.

For X subset U put A(X)={c in A : T_c subset X} and s(X)=|X|-|A(X)|. Strict Hall is equivalent to s(X)>=1 for every nonempty X: one direction follows by applying expansion to A(X) (or using |X|>=1 if empty); the converse uses X equal to a nonempty subfamily's trace union. Call X tight if nonempty and s(X)=1.

## The maximal tight sets form a canonical partition

A(X intersection Y)=A(X) intersection A(Y), while A(X) union A(Y) is contained in A(X union Y). Thus |A(X)|+|A(Y)| <= |A(X intersection Y)|+|A(X union Y)|. Subtracting from the vertex-cardinality modular identity proves submodularity of s.

If tight X and Y intersect, both their intersection and union are nonempty, hence have slack at least one. Their slacks sum to at most two by submodularity. Consequently the intersection and union are tight. Every singleton is tight, since all unsplit traces have at least two vertices. By finiteness, every singleton extends to a maximal tight set, and two distinct maximal tight sets cannot intersect. This yields a canonical partition P_1,...,P_r of U. Internal blockers A(P_i) have cardinality |P_i|-1 and are disjoint because every trace is nonempty. They satisfy the inherited strict Hall expansion. Unlike ordinary incidence components, these blocks need not be incidence components: some unsplit traces may cross multiple blocks.

## Exact quotient theorem (any tight-block partition)

Let P be any partition into nonempty tight blocks (not necessarily maximal). Let C be the unsplit labels whose trace is contained in no block. Delete all internal unsplit labels, retain C and all B. For each retained label replace each of its permitted sides by the set of blocks that it meets. No disjointness between the two projected sign sides is required. The number of retained labels is r-1, since the internal labels number sum_i(|P_i|-1)=|U|-r.

Then the original full family has strict Hall expansion for every permitted side selection if and only if the quotient family does.

Necessity: choose any nonempty retained subfamily J with one side per label. Let I be its touched blocks. Add every internal label of each block in I, choosing its only trace. The resulting union is contained in union_{i in I} P_i. Original expansion gives sum_{i in I}|P_i| >= |J|+sum_{i in I}(|P_i|-1)+1, so |I|>=|J|+1.

Sufficiency: choose any nonempty original subfamily with one side per label. Write J for its retained labels and J_i for the internal labels in block i. Let I be all blocks touched by the selected sides (including the internal traces). For each i in I the selected union within P_i has size at least |J_i|+1: if J_i is nonempty this follows from strict internal expansion; otherwise this follows from nonemptiness. If J is nonempty, quotient expansion forces |I|>=|J|+1; if J is empty, |I|>=1. Summing over disjoint blocks gives total union size at least sum_i|J_i|+|J|+1. Apply the side-selective criterion to the original signed profile.

## Strict residual expansion of the maximal quotient

For the canonical maximal tight partition, every nonempty subfamily J of crossing unsplit labels has quotient support I of size at least |J|+2. Indeed, |I|>=|J|+1 by the preceding necessity argument applied solely to unsplit labels. If equality holds then the union X of blocks in I contains all their internal labels and all J, so s(X)<=|I|-|J|=1. Hence X is tight. A crossing label touches at least two blocks; X therefore strictly contains some maximal tight block, contradiction. In particular each crossing unsplit trace meets at least three maximal blocks.

Thus maximal contraction separates a canonical internally tight part from a strictly expanding unsplit residual, even when the original unsplit incidence component is not tight. For example on U={0,1,2,3}, unsplit traces {0,1} and {1,2,3} lie in a single connected incidence component of slack 2. The canonical partition has blocks {0,1},{2},{3}; one crossing trace touches three blocks. Add a mixed blocker with sides {0,2},{1,3} (a minimal core: either side meets two blocks and its union with the crossing trace meets three). Directly: each selected singleton label touches >=2 vertices, each pair touches >=3, all three touch 4. This is a minimal core with a non-tight unsplit connected component, so the previous tight-component-only reduction did not apply.

If B is empty, U is tight by the label count and r=1. In general r=1+|B|+|C|. When r>1, the maximal quotient contains at least one mixed blocker, and its crossing unsplit subfamilies have the stronger +2 surplus.

The accompanying Lean candidate formalizes cardinal supermodularity of internal labels, intersecting tight-set closure and the +2 crossing-label inequality with the internal-count lower bound made explicit. The exact partition contraction is proved above at the mathematical level. This is not an asymptotic bound; nothing here bounds the number or sizes of the maximal tight blocks in rank-extremal triangle-free graphs.
