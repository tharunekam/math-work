# Joint diameter-cover and lattice-phase replacement via matching closure

2026-12-12 UTC. Bounded research handoff for w57, based on the observed worker head `3c079c6c870f527d2c3779d6e40afbc4cd9272f1`. Written mathematics; no Lean acceptance claimed. Extends PHASE-WEIGHTED-REFILL.md and PATCH-GAIN-BUDGET.md by optimizing the diameter cover jointly with the mixed refill, rather than fixing it first.

## Setup and exact criterion

Let A be a finite one-separated planar set of n>=2 sites, D=diam A, K=conv A, G its original diameter graph. Let Q be ANY finite one-separated set in int K (in particular a translated, rotated unit triangular lattice restricted to int K). Regard the A and Q labels as distinct even at coincident coordinates. Let B be the bipartite conflict graph on A,Q, with a conflict iff distance <1. For U subset A write nu(U) for the maximum matching size of B[U,Q], nu=nu(A), and g=|Q|-nu>=0. For T subset A define E(T) to be the original vertices in A minus T matched by EVERY maximum matching of B[A minus T,Q]. Define C(T)=T union E(T). Write V_D for the diameter terminals.

**Theorem.** A mixed packing of at least n sites selected from A,Q with all pair distances <D and minimum pair distance >=1 exists iff there is a T subset V_D with |T|<=g, nu(A minus T)=nu, and C(T) a vertex cover of G.

The condition remains equivalent if the restriction nu(A minus T)=nu is dropped. If K is empty-interior, Q is empty and the condition is false for D>0. Every global optimizer must fail the test for every Q. This is a statement about a strictly smaller diameter competitor; no claim that a new unit triangle in a same-diameter configuration implies one in A.

### Proof of sufficiency and alternating closure

For any T, compute a maximum matching M in the residual conflict graph. Start alternating reachability from all unmatched original vertices: traverse unmatched edges A->Q and matched edges Q->A. Write Z_A,Z_Q for the reachable sets. The standard Konig cover is

    C_B=((A minus T) minus Z_A) union Z_Q,

of size nu(A minus T). For completeness, no unmatched Q can be reachable, as that would yield an augmenting path. Each reached matched A has its matched Q reached, and conversely; each conflict edge has at least one endpoint in C_B. Exactly one vertex from each matched edge belongs to C_B, no unmatched vertices belong. Thus the complement is an independent set of size n-|T|+|Q|-nu(A minus T).

Moreover Z_A is EXACTLY the set of original vertices unmatched in at least one maximum matching. A reached original vertex can be made unmatched by flipping a simple even alternating path starting at an unmatched original vertex (or is already unmatched). Conversely if another maximum matching leaves a vertex unmatched that M matches, the symmetric difference component containing that vertex is an alternating path whose other endpoint is an original vertex unmatched by M: the component cannot have unequal matching cardinalities, because then one matching could be augmented. Traversing that path in reverse gives reachability. Hence E(T)=(A minus T) minus Z_A.

If C(T) covers G, the independent set Z_A union (Q minus Z_Q) is a one-separated packing of the displayed size, and no original diameter pair survives. Every new point lies in int K and so is strictly less than D away from every point of K (extend the segment beyond the interior endpoint otherwise). If |T|<=g then its size is >=n since nu(A minus T)<=nu. Taking n points and scaling down by their minimum separation if necessary contradicts global optimality. This also proves the sufficiency without the optional matching-rank restriction.

### Proof of necessity, with an explicit smaller paid set

Suppose a mixed strict-diameter packing has at least n sites. The discarded original labels H form a vertex cover of G. Its omitted labels form a conflict-graph cover of size at most |Q|, containing H. Therefore

    |H|+nu(A minus H)<=|Q|.                              (1)

We may shrink H to an inclusion-minimal diameter vertex cover inside H: the quantity on the left cannot increase, since restoring one original vertex increases matching size by at most one. Then H subset V_D.

Take a maximum matching on A minus H and extend it by augmenting paths in the full conflict graph until it is maximum, preserving all already matched original vertices. The resulting matching saturates exactly nu(A minus H) vertices outside H, since their restriction is itself a matching on A minus H and cannot exceed that rank. It thus matches exactly nu-nu(A minus H) original vertices in H. Let T be the unmatched members of H. Then

    |T|=|H|-nu+nu(A minus H)<=|Q|-nu=g,
    nu(A minus T)=nu.

Every a in H minus T is essential in A minus T: otherwise a size-nu matching missing a there would match at most nu-nu(A minus H)-1 vertices of H and therefore more than nu(A minus H) vertices outside H, impossible. Consequently H subset C(T), so C(T) covers G. This proves necessity and the theorem.

## Structural consequences and complexity

1. No arbitrary diameter-cover enumeration is required for a phase with g small. Enumerate T among diameter terminals of size <=g. One bipartite maximum matching and alternating reachability per T suffice; reject if a diameter edge has both endpoints in Z_A. The number of tests is at most sum_{j=0}^{min(g,|V_D|)} binom(|V_D|,j). This is polynomial for fixed g, not a fixed-parameter tractability claim. For g=0 it is a single matching and reachability test. In a planar one-separated configuration, |V_D|<=pi D for noncollinear A by the hull perimeter bound.
2. For any original optimizer and any Q, tau(G[Z_A])>=g+1 at T=empty. Indeed the maximal-lattice maximum independent set has n+g sites; removing a minimum cover of the diameter edges retained by Z_A would otherwise leave n. More generally, for every T subset V_D, with residual matching rank nu_T,

    tau(G[Z_A(T)]) >= |Q|-nu_T-|T|+1.                    (2)

This is useful when the right side is positive. The proof is exactly the same deletion from the explicit independent set, now of size n+|Q|-nu_T-|T|. At g=0 every phase therefore has a diameter edge with both endpoints individually forced to survive in EVERY conflict-only maximum independent set. To see this forced survival directly, unmatched originals belong to every maximum independent set; propagate along alternating paths because a minimum vertex cover chooses exactly one endpoint of each matching edge. Conversely the explicit independent set contains exactly Z_A. This is a global balanced-exchange obstruction, not a local gain bound.
3. Matroid formulation: the transversal matroid on A has rank r(U)=nu(U). The dual rank of a set H is r*(H)=|H|-nu+nu(A minus H). Thus the exact joint refill cost is nu + min_{H covers G} r*(H), and improvement is equivalent to a dual-matroid flat of rank <=g whose terminals cover G. Indeed closure of T in the dual is precisely C(T), since the rank increment of adding a outside T is 1+nu(A minus (T union {a}))-nu(A minus T), zero iff a is essential. The preceding elementary proof does not require matroid theory.
4. The joint optimum can be strictly better than taking a conflict-only maximum independent set and then removing a diameter cover. Abstract example: A={a,b,c,d,e}, Q={x,y,z}; conflict edges ax,cx,ey,ez; diameter edges ab,cd. Here nu=2,g=1. The maximum-lattice conflict-only maximum independent set is {a,b,c,d,y,z}, of size six, with residual diameter cover size two. Its best diameter-covered subset has only four sites. But T={a} leaves rank two; c and e become essential, so C(T)={a,c,e} covers both diameter edges, and {b,d,x,y,z} has five sites. This example is an abstract graph certificate, not asserted to have a planar packing realization with these diameter edges.

## Remaining mathematical obligation

The quantitative near-unit matching is not yet shown to force a lattice phase Q and a small paid set T whose alternating closure covers all original diameter edges. The result is a stronger, exact nonlocal exchange oracle and a necessary condition on every original optimizer. It handles zero-gain balanced swaps even when the local-gain approach is blocked by coherent dilation. No claim of an unrestricted exact-triangle proof or new kernel acceptance.
