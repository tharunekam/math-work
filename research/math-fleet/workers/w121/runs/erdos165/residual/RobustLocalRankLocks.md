# Robust local rank locks for deletion-critical graphs and signed splitting

Generation 23, Erdős 165. Mathematical auxiliary result, not a solution or a new asymptotic coefficient. We expose a local obstruction to both coordinated and arbitrary edgewise augmented splitting and a stronger restriction on using deletion-criticality alone.

## 1. The local rank lock

Let H be a finite graph with independence number a and deletion comparison |D| ≥ f(a)−f(α(H−D)) for every D⊆V, where f is increasing. Write d(r)=f(a)−f(a−r), 0≤r≤a. Let K be a vertex subset with α(H[K])=r<a, and let Y be disjoint from K. Suppose

    |N_H[K] ∪ Y| < d(r+1).

Then α(H−(N_H[K]∪Y))=a−r. Indeed if it were ≤a−r−1, the deletion comparison would give |N_H[K]∪Y|≥d(r+1). It is at most a−r because a maximum independent set of H[K] can be adjoined to any independent set in that antineighborhood. This also proves that every rank-maximizing independent set on K extends to a maximum independent set of H−Y.

In the cross-augmented split (generation 22), suppose X is independent, Y⊆V−X, and K misses Y. If an independent set of size r+1 exists on the augmented copies of K, then the full augmented graph on H−Y has rank ≥a+1 under the displayed inequality. Choose a set J of size a−r in the antineighborhood. Keep every exterior member of J and choose one copy for each J∩X. There is a nuance: the augmented graph adds edges between opposite-label split copies even if their base vertices are anticomplete. To ensure no new conflicts, require the local independent set on K to use a *uniform* split label i (or no split copies), and assign label i to J∩X. Its base vertices are anticomplete to K and J is independent, so all cross adjacencies involving exterior vertices are absent and all same-label copy edges are absent. The resulting set has at least a+1 vertices. The uniform-label condition is essential; the statement does not assert that a mixed-label local improvement necessarily extends.

## 2. A robust critical-edge criterion

Take K={x,u} for an edge xu crossing X,V−X with u∉Y and a≥2. Then r=1. Whatever the signing c, choose the copy x with label different from c(x,u) and keep u; these two are independent and have uniform split label. Thus the previous lemma shows

    |N_H[x] ∪ N_H[u] ∪ Y| < d(2)
       ⇒ α(F_c−Y)>a for EVERY edgewise signing c.

In a triangle-free graph, N_H(x) and N_H(u) are disjoint for adjacent x,u and their union already contains both endpoints. Consequently a necessary condition for ANY safe augmented split is

    deg_H(x)+deg_H(u)+|Y| ≥ d(2)

on every surviving edge crossing X,V−X. The exact union condition is stronger when the puncture intersects the neighborhood. For f(a)=c a²/log a, d(2)=(4c+o(1))a/log a. This is not a contradiction in general: deletion-criticality does not ensure a surviving edge of degree sum below that scale.

Equivalently, such a low-cost edge is independence-critical in H−Y at rank a: the antineighborhood provides a−1 vertices independent of its two endpoints, yielding an (a+1)-set with precisely that one edge. In particular all such surviving exterior endpoints have singleton traces in the coordinated model. This is a robustness statement about actual witnesses, not merely supports.

More generally, for a nonempty induced matching K of r edges, each crossing X and V−X, the selected split endpoints are independent. Choose any one exterior endpoint u and choose the common label opposite its incident sign. The r split endpoints plus u form a uniform-label independent (r+1)-set, since there are no cross-edges between distinct matching edges. Thus a safe split must have |N[K]∪Y|≥d(r+1) whenever r<a. This gives a certificate using overlapping closed neighborhoods rather than the sum of the individual degree bounds.

## 3. A barrier to a universal property-B strategy

Call an edge rank-critical if deleting it raises independence number. Any graph H can be pruned by sequentially deleting noncritical edges until a spanning edge-critical graph H' of the same rank is obtained. This standard pruning fact is not new (see Jörgen Backelin, Ramsey calculus, §2 definitions, https://staff.math.su.se/joeb/public/Ramsey/Ramsey.pdf). If H is triangle-free and deletion-critical for f, H' is too: α(H'−D)≥α(H−D), so the right side of the deletion comparison cannot increase. Its vertex count and rank are unchanged. The original surplus n−f(a) is unchanged. If d(1)>1, H' has no isolated vertices by the deletion comparison.

For every rank-critical edge xu, an independent set of size a+1 in H'−xu must include both endpoints and induce precisely the edge xu in H'. (Deleting one edge increases rank by at most one.) In any independent split X containing x but not u, this witness lifts to the augmented graph for EVERY edgewise signing by using the same label on all split vertices, opposite c(x,u). Every other exterior adjacency is absent. Thus an unpunctured, nonempty independent split in a pruned non-isolated H' can NEVER preserve rank; its trace family has a singleton for every exterior neighbor of X. The same argument applies after a puncture whenever a surviving crossing edge has an (a+1)-witness avoiding the puncture.

This is important for the deletion-critical route: if hypothetical counterexamples exist, one can make them simultaneously deletion-critical and edge-critical without losing surplus. Hence the assertion that every such graph has a nonempty safe unpunctured split is impossible on that class. It does not preclude a proof exploiting saturation (pruning need not preserve saturation), a puncture hitting all relevant witnesses, or a different surgery. Do not treat property B as a universal consequence of deletion-criticality.

## 4. Two uniform layer bounds

In H−Y retain all exterior edges; for i∈{0,1}, keep just the X-to-exterior edges with c(x,u)=i. Call this graph H_i. Since X is independent, it is isomorphic to the induced subgraph on all exterior vertices and the uniform i copies of X. Therefore safe augmented splitting requires α(H_i)≤a for both i. In the coordinated case these two conditions are also sufficient because the induced split-copy graph is complete bipartite and every independent set uses a uniform label.

For each T⊆X, put N_i(T)={u∈V−(X∪Y): some x∈T has xu∈E and c(x,u)=i}. Any independent set of H avoiding Y∪T∪N_i(T) extends by T in H_i, so its rank is at most a−|T|. The deletion comparison now gives, separately for both i,

    |N_i(T)| ≥ max(0,d(|T|)−|Y|−|T|).

In a coordinated signing the two neighbor sets are disjoint. Hence writing n=|V|,

    n−|X|−|Y| ≥ 2 max(0,d(|T|)−|Y|−|T|).

In an arbitrary edgewise signing they may overlap, but counting incident edges gives

    Σ_{x∈T} deg_{H−Y}(x) ≥ 2 max(0,d(|T|)−|Y|−|T|).

In particular, for a sequence of deletion-critical graphs with f(a)=c a²/log a, c>1/2, |Y|=o(a²/log a), and |X|/a→θ, coordinated safety forces 2c(2θ−θ²)≤1 by the known upper coefficient 1. This rules out θ>1−sqrt(1−1/(2c)). It is a necessary condition, not an upper-bound proof. For X a maximum independent set, there is also the elementary singleton obstruction from any exterior vertex.

## Scope and next action

These are exact deterministic graph arguments, independent of occupancy. The Lean module formalizes the deletion lower-bound extraction, independent uniform lift, single-edge witness construction, and robust critical-edge obstruction. The matching and layer cardinality bounds are mathematical proofs unless separately formalized. Finite audits test the rank implications against exact graph recursion, not evidence of a solution of the root. The new direction is to investigate puncture hitting numbers for critical-edge witnesses, or a surgery outside the uniform-label class. The complete Erdős 165 root remains open.
