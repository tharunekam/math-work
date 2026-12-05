# Rank-extremal reduction and grafting around independent blockers

This is an auxiliary result for Erdős 165, not a solution of the Ramsey root. It changes the choice of deletion-critical witness, using true maximum-order triangle-free graphs rather than only induced subgraphs of a fixed graph. The one-vertex extension observation is elementary; no priority claim is made. The many-blocker grafting inequalities below provide a new research constraint in this worker's line.

## Choose deletion-critical witnesses that are also rank-extremal

Write M(a)=max{|V(H)| : H triangle-free, alpha(H)<=a}=R(3,a+1)-1 for a>=1, and M(0)=0. This maximum exists by the finite Ramsey theorem. A maximizer has alpha=a: if alpha<a, an isolated vertex increases order and keeps alpha<=a.

Fix c>1/2 and f(a)=c a^2/log(a) for a>=3 with an increasing extension to the smaller integers. If the upper coefficient c is violated by an unbounded surplus, choose A along those violations and maximize M(b)-f(b) over integers 0<=b<=A. Let a be a maximizing rank and H an M(a)-vertex triangle-free graph. The surplus tends to infinity and a tends to infinity, since each bounded rank has bounded order. Every induced subgraph H-D has rank b<=a<=A and order at most M(b). Consequently

    |D| >= M(a)-M(b) >= f(a)-f(b).

Thus all the earlier deletion-critical inequalities hold, while H now has the additional exact property that no triangle-free graph of rank at most a has more vertices. H can also be chosen edge-maximal without changing rank. This reduction does not require proving a new Ramsey bound.

## Exact independent avoidance and extension

For any independent set A in H, alpha(H-A)=a. Otherwise add one new vertex adjacent exactly to A. This creates no triangle and every independent set containing the new vertex has size at most a. That would give a triangle-free graph of rank at most a and order M(a)+1. Contradiction.

In particular every maximum independent set has a disjoint maximum independent set, so the first two greedy layers have exactly equal rank. Also every vertex v belongs to a maximum independent set: take a maximum set avoiding N(v); if it did not contain v, adding v would contradict maximality. More generally if T is independent and its open neighborhood N(T) is independent, every T extends to a maximum independent set by avoiding N(T). It suffices that T have an independent union of neighborhoods, not just that the graph is triangle-free.

For a maximum reference set S, every outside vertex now has extension gap g(x)=0. The forced-edge argument in SupportConnectivity.md therefore activates every support edge at slack ONE, uniformly in every reference S. In combination with the earlier critical reference-cut bounds, the full support graph is connected and robust against outside-only deletions already at slack one, not merely logarithmic slack. This is a genuine strengthening of the witness reduction, not a proof that all edges are active at slack zero.

## General grafting profile

Let H have order n and rank at most a, let Z be a deleted vertex set of size z and G=H-Z. Let K be any finite triangle-free graph disjoint from G. Assign an independent neighborhood P(p) subset V(G) to each gadget vertex p in V(K), and require P(p) and P(q) disjoint whenever pq is an edge of K. Keep the old edges of G and K and add exactly the cross edges joining p to P(p). The resulting graph F is triangle-free: a mixed triangle with two old vertices would violate independence of a P(p); one with two gadget vertices would violate disjointness along their edge.

For each p let d_p=a-alpha(G-P(p)). Assume that for every nonempty independent set J in K there exists p in J with |J|<=d_p. Then alpha(F)<=a. Indeed, an independent set in F decomposes into an old part I and a gadget part J. If J is empty, |I|<=a. Otherwise I avoids P(p) for every p in J, so the witness p gives |I|+|J|<=a-d_p+|J|<=a.

Hence the exact order inequality is

    |V(K)| <= z + M(a)-n.

In particular, for a rank-extremal H, any such graft has at most z new vertices. This is a conditional gadget criterion, not a conditional solution to the original root. More generally the exact rank of the graft is

    max_{J independent in K} ( |J| + alpha(G - union_{p in J} P(p)) ).

The formula follows in both directions by decomposition and taking a maximum old part for each J. The simpler profile above is sufficient but not necessary.

## Two independent blockers: quantitative intersection

Take independent sets A,B in G, initially disjoint, and put r=a-alpha(G-A), s=a-alpha(G-B). Add K_{r,s}, assigning A to each vertex of its first part and B to each vertex of its second part. Every independent gadget set uses only one part, so the profile holds even for unequal r,s, including empty parts. This yields r+s<=z+M(a)-n.

If A,B are not disjoint, first delete their intersection from G (at cost |A intersect B|) and use A-B and B-A as the neighborhoods. The two ranks after deleting the corresponding neighborhood are unchanged from G-A and G-B. Thus, without any disjointness assumption,

    (a-alpha(H-(Z union A))) + (a-alpha(H-(Z union B)))
       <= z + |A intersect B| + M(a)-n.

For n=M(a) and z=1, any two independent sets that block every maximum independent set in the punctured graph must intersect. This is stronger than the separate bounds on the two rank deficits. Taking A=N_G(u), B=N_G(v) for an edge uv in G makes the two neighborhoods disjoint by triangle-freeness. Their respective deficits are the losses in maximum extension through u and v (relative to a), since a largest set avoiding N_G(u) contains u. Thus the two extension losses across any edge sum to at most z in a rank-extremal witness.

## Many near-maximum layers and independent-blocker packing

Suppose A_1,...,A_q are independent subsets of G, pairwise disjoint, and each has deficit at least d>0. If K is any q-colorable triangle-free graph with alpha(K)<=d, assign a gadget vertex the set A_i corresponding to its color. Neighboring gadget vertices have disjoint neighborhoods and every independent gadget set has size at most d. Thus

    |V(K)| <= z + M(a)-n.

This applies more generally whenever K maps homomorphically to the disjointness graph of the available blockers, without their being pairwise disjoint.

For a rank-extremal H and z/d bounded by a fixed C, as d tends to infinity the number q of pairwise disjoint such blockers must be bounded by a constant depending only on C. Choose a fixed finite triangle-free graph L with |L|/alpha(L)>C (unbounded chromatic-independent ratio follows already from the established Ramsey lower bound). Let k=alpha(L), q0=chi(L). Blow up each vertex of L into an independent set of floor(d/k) twins. The blow-up is triangle-free, q0-colorable, and has rank k floor(d/k)<=d. Its order is |L| floor(d/k)>C d>=z for all sufficiently large d. If q>=q0 the grafting criterion contradicts extremality. This proof uses only a fixed L and hence is uniform for all such H,Z and blockers.

In particular, in the deletion-critical rank-extremal witnesses above, for any puncture of order z=Theta(log a), any pairwise disjoint collection of independent layers has only a bounded number of layers A_i with alpha(H-(Z union A_i))<=a-epsilon z, for each fixed epsilon>0. The bound depends on epsilon, not a or the number of layers. For growing collections, almost all of the layers are avoidable up to o(z) slack, in the sense that for every fixed epsilon the fraction with deficit >=epsilon z tends to zero. If Z is empty, every independent layer is exactly avoidable by the one-vertex argument.

These results constrain how microscopic punctures can create many independent blockers. They do not establish an asymptotic equivalent or a new leading coefficient. Next investigate the incidence geometry of the large family of maximum sets avoiding individual layers, or construct a gadget whose rank bound uses unions of neighborhoods rather than merely the sufficient one-witness profile.

## Formalization

RankExtremalGrafting.lean implements the finite sum-type triangle-free graft, the independent-set rank decomposition upper bound under a variable deficit profile, the generic order consequence, a uniform-deficit corollary, and the unequal complete-bipartite blocker graft. The order hypothesis is explicitly restricted to the constructed finite sum type, so it is supplied by rank extremality; it is not an assumption of the Ramsey conclusion. The asymptotic witness selection and blow-up argument are mathematical proofs above. This module is a research candidate until the pinned compiler and axiom audit succeed. No OMA.solution or prize filing.
