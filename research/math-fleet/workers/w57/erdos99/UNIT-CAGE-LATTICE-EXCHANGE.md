# Unit-boundary cages: erosion-free lattice exchange and a global defect budget

2026-12-09 UTC. w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. Inputs: PATCH-REPLACEMENT.md, RHOMBIC-AREA-EXCHANGE.md, SINGLETON-RIM-INCIDENCE.md. All old sites are original sites of A, not sites of a contact-minimal replacement. The global step uses fixed-cardinality optimality.

## 1. Unit boundary shielding (independent geometric lemma)

Let P be the closed region of a simple polygon with boundary vertices in a finite one-separated set A and every boundary edge of length exactly one. The boundary contains no other sites of A: a nonvertex site on a unit edge is at distance <1 from one endpoint. Write V for the boundary vertices.

If p is strictly inside P, q is outside P, and both are at distance at least one from every v in V, then |p-q|>=1. Indeed the segment pq meets a boundary edge ab at z (possibly at a vertex). Choose e in {a,b} nearest z, so |z-e|<=1/2. By triangle inequality |p-z|>=1-|z-e|>=1/2 and |q-z|>=1/2. Since z is on pq, |p-q|>=1. The argument needs neither convexity of P nor slack of the original contacts. For a point q in V the separation is already a hypothesis. More generally a boundary edge of length at most s gives the bound 2-s across that edge.

Thus replacing all original interior sites of P by ANY one-separated set inside P separated from V preserves one-separation with the entire exterior, without eroding P by a unit strip. This does not assert that the old interior sites can move continuously to the new ones.

## 2. Exact lattice capacity in a short-triangulated cage

Assume in addition that V lies in a translate/rotation Lambda of the triangular lattice of unit spacing. Since the polygon edges are unit, each is an edge of the elementary triangular tiling. The open interior of each elementary tile misses the polygon boundary, so it lies entirely inside or entirely outside. Consequently P is a union of finitely many elementary triangular tiles. The elementary tiling restricted to P triangulates it with vertices exactly Lambda intersect P. Denote by b=|V| the boundary count, by I_L the number of lattice sites in int(P), and by I the number of ORIGINAL sites in int(P). There are no extra boundary lattice sites because the boundary edges are unit.

Suppose P has a straight-line triangulation on exactly the vertices A intersect P (no auxiliary vertices), with every edge of length in [1,R], R<=21/20. Write F for its faces, and a(T) for the area of a triangular face T. Euler's formula for a triangulated disk and edge incidence imply
    |F|=2I+b-2,
    area(P)=(sqrt(3)/4)*(2I_L+b-2).
For the second identity use the elementary tiling and the same Euler count.

For a triangle T with squared side lengths x,y,z in [1,R^2], Heron's identity says
    16 a(T)^2 = 2xy+2yz+2zx-x^2-y^2-z^2.
Each coordinate derivative of this polynomial is at least 2(2-R^2)>0 throughout the box. Integrating along a coordinatewise path from (1,1,1) gives
    16(a(T)^2-3/16) >= 2(2-R^2)*((x-1)+(y-1)+(z-1)).
All these side triples are nondegenerate (R<2), and a(T)<=R^2/2, so a(T)+sqrt(3)/4<1. As 2(2-R^2)>1.6, division yields
    a(T)-sqrt(3)/4 >= (1/10)*sum_{e in sides(T)} (|e|^2-1).
Equality a(T)=sqrt(3)/4 is possible only if all three sides are exactly unit.

Subtracting the two face-area counts gives an exact NONNEGATIVE INTEGER surplus:
    S(P)=I_L-I = (2/sqrt(3))*sum_{T in F}(a(T)-sqrt(3)/4).
Thus
    S(P) >= (1/(5 sqrt(3)))*sum_{T in F} sum_{e in sides(T)} (|e|^2-1).     (1)
If any face has a nonunit edge, S(P)>=1. If S(P)=0, EVERY face of the original triangulation is an exact unit equilateral triangle. In particular a triangle-free original configuration gives S(P)>=1. This assertion concerns exact equality in the original configuration only in the zero-surplus case, not the triangles in a lattice replacement.

## 3. Simultaneous cage exchange and the diameter-cover budget

Let A be an original global diameter minimizer with n>=3, D>1, and write tau for the minimum vertex cover cardinality of its original diameter graph. Consider ANY finite family of cages P_j as in section 2 with pairwise disjoint interiors. Their lattice phases may differ arbitrarily. Since the boundary vertices are in A and each simple polygon is in their convex hull, P_j lies in conv(A). Every interior point lies in int(conv(A)), hence has distance strictly less than D from every point of conv(A). Thus no diameter endpoint of A is an old interior site.

For each j, replace the original sites in int(P_j) by all sites Lambda_j intersect int(P_j), retaining all boundary vertices. Section 1 shows compatibility with every original site outside the respective cage (including other cage boundary vertices, which cannot lie inside it because the interiors are disjoint). New points in distinct cages are separated as well: each new point is at least one away from every boundary vertex of the other cage by the already established original/new separation, and the shielding lemma applies across that other cage boundary. A new interior point of one cage cannot lie on the boundary of another, again by disjointness of the interiors and the fact each closed polygon is the closure of its interior.

The result is a one-separated configuration of n+sum_j S(P_j) sites in conv(A), with no new diameter pairs. All old diameter endpoints remain old sites. Remove an original diameter cover of size tau, and if sum_j S(P_j)>=tau the remaining set contains at least n points and has diameter strictly smaller than D. Choose exactly n and, if its attained minimum distance is >1, rescale by the reciprocal of that distance. This contradicts true global optimality at cardinality n.

Therefore
    sum_j S(P_j) <= tau-1.                                                   (2)
In particular a triangle-free optimizer cannot have tau or more such disjoint cages. Using the prior FREE-SITE-EXCHANGES.md cover estimate tau<=1+floor(pi D/2), the number of such cages is <=floor(pi D/2). Combining (1) and (2) gives
    sum_j sum_{T in F_j} sum_{e in sides(T)} (|e|^2-1)
        <= 5 sqrt(3)*(tau-1).
This holds also without triangle-freeness. It is an exact erosion-free budget; no boundary length penalty or lattice averaging is involved.

## Scope and remaining obstacle

The short graph is not known to furnish these cages: it needs EXACT unit boundary edges in one lattice phase, and a short triangulation of the original interior. Even dense near-triangles or global approximate phase clustering do not give that exact boundary condition; a rhombic lattice with a non-60-degree angle is a counterexample to such a direct inference. The result identifies a way to turn a local exact-boundary certificate into an integer gain that can pay for a global diameter-cover deletion, independent of how small the positive near-edge excesses are. It neither excludes the unrestricted nonunit matching nor proves the root. No Lean acceptance or submission is claimed.
