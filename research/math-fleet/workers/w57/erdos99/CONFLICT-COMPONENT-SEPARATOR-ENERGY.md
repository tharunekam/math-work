# Weighted conflict-component separator constraint in original optimizers

2026-12-12. Written continuation; uses PERIODIC-EDGE-ENERGY.md,
STRICT-LATTICE-HALL.md and the original residual-cover replacement argument.
No new Lean acceptance.

Let A be an ORIGINAL n-point diameter-minimizing one-separated packing
with nonempty-interior convex hull K and diameter D>1. Fix ANY unit
triangular lattice L. Let G_D be its original diameter graph and
T any vertex cover of G_D (possibly including additional arbitrary sites).
Define X=A minus T. Form the finite full-lattice bipartite conflict graph
of X and N(X), joining an original to a lattice label at distance <1.
Call a component interior if all its lattice vertices are in int K.
Write S_C for the nonempty original vertex set of each such component
and g_C=|N(S_C)|-|S_C|. The components' label sets are disjoint.

## 1. Joint weighted component budget

For every choice of T and lattice phase,

    sum_{C interior} g_C <= |T|-1.                         (1)

Indeed replace all original vertices in these components by ALL their
lattice neighbors. All inserted sites are unit-separated from one
another and from every retained original (a conflict would join the
components). The inserted sites lie in int K and hence have distance
strictly <D from every point of K: if the distance were D, extend the
segment slightly within int K to contradict diam K=D. Every retained
original pair has distance <D because T covers the original diameter
graph. The resulting configuration has
n-|T|+sum_C g_C sites and strictly smaller diameter. If that number
were >=n it could be reduced to n and scaled to minimum distance
exactly 1, still with smaller diameter. This proves (1).

For any matching M_C of original pairs in S_C of lengths <=21/20,
put E_C=sum_{e in M_C}(|e|^2-1). The periodic-energy theorem applied
separately to S_C gives

    g_C >= ceil(E_C/(4c0)),   c0=sqrt(3)/2.                 (2)

If S_C is not a subset of L, strict full-lattice Hall gives g_C>=1.
Thus for a generic lattice translation avoiding A,

    sum_{C interior} max(1,ceil(E_C/(4c0))) <= |T|-1.       (3)

One can instead use the whole near-edge graph with denominator 12c0,
or a disjoint almost-unit triangle family with denominator (72/17)c0.
No additivity of competing bounds within one component is asserted:
take the maximum of the different valid lower bounds there.

The integer ceilings are important. Distinct confined components each
cost at least one extra lattice site even if every individual nonunit
edge has an arbitrarily small excess. Therefore a phase and deletion
set for which (3) fails is an exact shortening certificate, independent
of the size of the smallest real nonunit gap.

## 2. Relative separator formulation

Define a graph J on A and one extra root *. Two distinct originals
are adjacent if they have a common strict conflict neighbor in L.
An original is adjacent to * if it has a conflict neighbor in
L outside int K. This definition is independent of T; induced deletion
of T preserves adjacency of every pair of surviving originals.
The interior conflict components in section 1 correspond precisely
to the components of J minus T not containing *. For generic phase,

    number of nonroot components of J minus T <= |T|-1       (4)

for EVERY vertex cover T of G_D, even one enlarged by arbitrarily
chosen original sites. This is a necessary relative toughness-type
condition, not a claim of ordinary graph toughness.

In particular let H be any diameter cover, and W a subset of A minus H
whose vertices have no root adjacency. Put B equal to the neighbors
of W in J lying in A minus (W union H). Choose T=H union B.
Then the components of J[W] are interior components of J minus T.
Consequently, for any matchings M_C in those components,

    sum_{C component of J[W]} max(1,ceil(E_C/(4c0)))
          <= |H|+|B|-1.                                    (5)

For W independent in J, this yields |W|<=|H|+|B|-1. For W
with many disjoint nearly unit edges contained in distinct components,
(5) certifies an integer component cost without requiring a uniform
lower bound on their nonunit gaps.

There is also a simple depth consequence. Each edge of J between
originals has Euclidean length <2 by the triangle inequality through
its common conflict neighbor. A root-adjacent original has distance
<1 to the boundary of K, since its open unit disk reaches outside
int K. If an original x of boundary depth >=r>=1 belongs to a
root-connected component of J minus T, a simple path to a
root-adjacent vertex has at least (r-1)/2 original-original steps.
It therefore traverses more than (r-1)/2 original vertices.
Consequently among sites of depth >=r, at most
(|T|-1)*floor((r-1)/2) can belong to components with at most
floor((r-1)/2) original vertices. Such components cannot reach root,
and (4) bounds their count. For r=o(D), |T|=O(D) (e.g. take a
minimum diameter cover), the number is o(D^2). This does not say
that the other components are single crystal grains or that their
root paths are disjoint.

## 3. Open obligation

The previous arithmetic matching and near-unit triangle count do
not ensure the existence of a phase and T violating (3) or (5).
In particular a coherent slightly expanded lattice patch can have
one large conflict component, making the integer rounding gain small.
A new geometric step would have to force many independent confined
components, force a large total energy, or use actual diameter
terminal geometry to turn a root-connected component into a
shortening deformation. All assertions above are on the original A;
no exact triangle or universal target is proved.
