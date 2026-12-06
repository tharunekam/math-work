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

## 5. Strictness and limits, checked finite examples

The induced-matching neighborhood certificate can be strictly stronger than all individual-edge degree-sum tests. On vertices 0 through 9 use the triangle-free graph with edges

    01 02 07 13 16 19 23 25 34 38 47 59 68 79 89.

The independence polynomial, by direct subset enumeration, is 1+10z+30z²+33z³+11z⁴; hence a=4. Choose X={2,4}, Y=empty, and let K={2,5,4,7}; H[K] consists of two matching edges 25 and 47. Use actual minimum deletion costs d(s)=min{|D|:α(H−D)≤a−s}. The proof of section 1 uses only these costs. Here d(2)=5: a triangle-free graph of rank at most two has order at most five by R(3,3)=6, and the vertices 0,1,2,5,9 induce a 5-cycle. Also d(3)=8 since rank at most one means clique and the graph is triangle-free with an edge. The closed neighborhood of K has exactly seven vertices {0,2,3,4,5,7,9}; its complement {1,6,8} has rank two. Thus 7<d(3)=8 locks rank, while the five boundary edges 02,23,25,34,47 have closed-neighborhood sizes 6,7,5,6,5 respectively, none less than d(2)=5. The matching theorem therefore certifies unsafety although the individual-edge threshold is inconclusive. This is a finite example, not a rank-extremal graph.

A different obstruction limits attempts to prove an adequate puncture transversal bound using only critical-edge witnesses. Let H=C7, X={0,2,4} in cyclic order, and Y={5,6}. This H is edge-critical, a=3, and every deletion of at most two vertices leaves rank three (two punctures leave one path on five vertices or two paths whose orders sum to five). Thus |Y|=2<min(d(1),|X|)=3, where d(1) is the actual rank-lowering cost. Yet H−Y=P5, which has no edge whose deletion raises rank: each of the four possible deletions gives two paths on a total of five vertices, one of even and one of odd order, with total rank three. In particular every original (a+1)-witness inducing exactly one boundary edge meets Y. This disproves the proposed bound that these witnesses alone always have transversal number at least min(d(1),|X|), even in a triangle-free edge-critical graph. Nevertheless a singleton exterior TRACE can survive with multiple crossing edges: X is a maximum independent set of the surviving P5 and adding either exterior vertex induces a two-edge star. In the coordinated model this gives an oversized uniform-label witness. Do not conflate a singleton trace with a single-edge witness.

Both examples were checked independently by direct subset enumeration. The comprehensive finite audit covered 443 graphs; 383,596 actual augmented-rank comparisons, 14,851 local rank locks, 16,124 robust edge and 16,124 robust matching checks, and 1,117,492 layer inequalities passed. In the initial audit the field prunedSplitChecks counts unpunctured splits with a critical crossing edge in the ORIGINAL input graph, while prunedGraphsChecked tests the pruning operation itself; it does not count splits on each pruned graph. The original small-family audit had no strict matching-vs-pair example; the separate ten-vertex example above supplies one. The universal critical-edge puncture claim is false, and must not be used in a continuation.
