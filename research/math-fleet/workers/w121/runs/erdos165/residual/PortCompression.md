# Independent-boundary port compression and exact pair-port covers

W121 generation 32. Auxiliary mathematical results for Erdős 165, not a root solution or a literature-priority claim. This extends weighted quotient compression when a puncture overshoots the required rank drop.

## Exact rank profile of a port substitution

Let H be triangle-free, B a vertex block, E=H-B, and T=N_H(B) outside B. Suppose T is independent. Write b=alpha(E), q=alpha(E-T). Replace B by a disjoint triangle-free graph K with an independent port P, joining every vertex of P to every vertex of T and adding no other cross-edges. This remains triangle-free: a triangle meeting both sides would require an internal edge in T or P. Its rank is exactly

    max(q+alpha(K), b+alpha(K-P)).

Indeed every independent set either avoids T, in which case its old portion has size at most q, or avoids P, in which case its gadget portion has size at most alpha(K-P). Both sums are attained by independently maximizing their two disjoint portions. Thus for a target cap A>=b, put p=A-q, s=A-b, with p>=s>=0. Precisely the gadgets with alpha(K)<=p and alpha(K-P)<=s preserve this cap. Define C(p,s) to be their maximum order over triangle-free K and independent P. Writing M(s)=R(3,s+1)-1, M(0)=0, gives

    C(p,s) <= p+M(s),

since |P|<=p and K-P has rank at most s. In a rank-extremal H of rank a, independent avoidance from RankExtremalGrafting.md gives alpha(H-T)=a (otherwise a new vertex adjacent to T increases order without increasing rank). The disconnected graph H-T consists of B and E-T, so if r=alpha(B), then q=a-r. If deletion of B drops rank by u>=t>=1, and A=a-t, then p=r-t and s=u-t. The exact port surgery yields the necessary inequality

    |B| >= M(a)-M(a-t)+C(r-t,u-t).

This is stronger than the single-block weighted-quotient bound whenever s>0 and C(p,s)>p. If the puncture drops rank by exactly t then s=0 and the old twin construction is optimal in this port model; no claim to improve the exact-drop case.

## Hall port covers

Let L be any simple graph, choose p independent port vertices, and choose each port's neighborhood to be an independent subset of L. There are no port-port edges. For an independent U of L, let h(U) count port vertices whose neighborhood meets U. The augmented rank is exactly

    max_{U independent in L} (|U|+p-h(U)).

For fixed U all the other p-h(U) ports may be taken. Hence the rank is at most p iff h(U)>=|U| for every independent U. This is a Hall condition on independent subsets only. Empty port neighborhoods can pad any feasible cover to a larger p.

### Exact pair-port cover theorem (arbitrary L)

Restrict all port neighborhoods to size at most two, and let nu be the maximum number of vertex-disjoint induced three-vertex paths in the complement of L. The minimum number of port vertices needed for the Hall condition is exactly

    |V(L)| - nu.

Proof of the lower bound: regard each two-vertex neighborhood as an edge of a multigraph on V(L), each singleton neighborhood as a mark, and ignore empty neighborhoods. Every edge lies in the complement of L. For a connected component D of this multigraph on d vertices, at least d-1 edges occur. If D is independent in L, the Hall condition on U=D forces at least d ports assigned to D (no port joins distinct components). Otherwise D contains a pair adjacent in L; its induced complement is connected and not complete, hence contains an induced three-vertex path by taking the first three vertices of a shortest path between nonadjacent vertices in that complement. Such components are vertex-disjoint, so there are at most nu of them. Summing gives at least |V(L)|-nu nonempty ports. Repeated pairs and singleton marks cause no exception, and isolated vertices are components.

For the upper bound, take nu disjoint induced complement paths x-y-z. Give each two ports with neighborhoods {x,y} and {y,z}, and each leftover vertex its own singleton port. An independent U in L cannot contain all three vertices of any packed path because xz is an L-edge. Any one selected vertex meets at least one of the two ports; any two selected vertices meet both. Summing across the disjoint pieces proves Hall with precisely |V(L)|-nu ports.

If L has rank at most two, ALL possible nonempty independent port neighborhoods have size at most two, so this formula is the unrestricted minimum. For general triangle-free L of rank s and n vertices, nu >= max(0,ceil((n-2s)/3)): greedily remove a triple inducing exactly one L-edge whenever more than 2s vertices remain. The residual must have an edge uv (an independent residual has at most s vertices), and N[u] union N[v] has size deg(u)+deg(v)<=2s because the graph is triangle-free and uv is an edge. Thus there is a third vertex anticomplete to u,v. This gives C(p,s)=p+M(s) for any p>=M(s)-nu(L) for some rank-s extremal L. In particular p>=M(s)-max(0,ceil((M(s)-2s)/3)) suffices. Another sufficient bound is p>=s chi(L): use s identical ports per color class, so each nonempty independent U meets at least s ports. These are sufficient thresholds, not a general exact classification for s>=3.

## Exact small-slack port capacity

For p>=s, the complete classification for s<=2 is

    C(p,0)=p.
    C(1,1)=2; C(p,1)=p+2 for p>=2.
    C(2,2)=5; C(3,2)=7; C(p,2)=p+5 for p>=4.

For s=0 the gadget is just an independent port. A triangle-free rank-one graph has at most two vertices, attained by an edge. For p>=2, take a private edge, one distinct port attached to each endpoint, and p-2 isolated ports: the Hall condition holds since private independent sets have at most one vertex, attaining p+2. The triangle-free rank-two maximum is five: for each vertex both its neighborhood and its other nonneighbors have size at most two, the latter since they must induce a clique. Equality forces every vertex degree two and hence the graph is C5. For p=2 use that C5 with no port. For p=3 the upper bound eight could be attained only by three ports and a private C5. The exact pair-cover theorem applied to the private C5 (whose complement is C5) requires five minus one = four ports, ruling out eight. Seven is achieved by two ports on disjoint independent pairs of C5: selecting both ports leaves at most one private vertex, selecting one leaves at most two. For p>=4 use four ports on the four consecutive edges of a spanning path of the complement C5, or equivalently a packed induced P3 and two singleton ports, then pad with isolated ports. The exact pair-cover theorem proves rank p and the upper bound is attained.

## Strict comparison and limitations

H=K1,3 with B its three leaves and T its center is already saturated triangle-free. Its rank is 3, and deleting B leaves rank 1. Target A=2, p=2, s=1. The old single-fiber weighted twin compression retains at most two leaves; the port gadget P4 (endpoints the port, middle edge private) retains four vertices and makes the resulting graph C5 of rank two. This is a strict actual order improvement from three to five output vertices. H is not rank-extremal, so there is no contradiction.

The proof supplies exact finite constraints on a rank-extremal graph possessing an independent-boundary overshooting block. It does not prove such a block occurs with small enough deletion cost, nor improve the Ramsey coefficient. In particular the independent-boundary condition is strong in saturated graphs. The independent audit exhausts all labelled simple graphs through five vertices for the pair-cover formula, and independently constructs and ranks all small port gadgets for p<=4 and s<=2. Lean candidate formalizes triangle-freeness and the rank-cap decomposition on finite sets; the global extremal and pair-packing arguments above are mathematical proofs, not claimed kernel-accepted.
