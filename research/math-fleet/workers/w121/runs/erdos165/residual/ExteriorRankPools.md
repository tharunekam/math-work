# Exterior rank pools and two-color vertex-Ramsey obstructions

W121 generation 24. Auxiliary exact graph theorem. No prize solution, new coefficient, or claim of literature priority.

## Exterior rank pool

Let H be a finite triangle-free graph with alpha(H)=a; let X be an independent split set, Y disjoint from X, O=V(H)-(X union Y). Fix the coordinated exterior coloring c:O -> {0,1} of CrossAugmentedSplitting.md. For any K subset O put

    D(K)=Y union K union {v in O : v has a neighbor in K},
    q(K)=alpha(H-D(K)),
    r(K)=a-q(K).

For either bit j and any independent T subset K of color j, choose a maximum independent set I of H-D(K). I and T are disjoint and no edge joins T to I-X; all crossing edges between I and T terminate in I intersect X. Assign all split vertices of I label 1-j and keep I-X and T. This gives an independent set of the augmented graph F_c-Y of size q(K)+|T|: within I no base edge exists; all copies have the same label, and every edge from a copy to T has the wrong forbidden label. No extra edges can appear between the exterior vertices. Therefore

    alpha(F_c-Y) >= q(K)+max(alpha(H[K intersect c^-1(0)]), alpha(H[K intersect c^-1(1)])).

In fact the same inequality holds for any independent I disjoint from K,Y and anticomplete to K outside X, with |I| in place of q(K). This theorem is local and needs neither global rank extremality nor edge-criticality.

Define psi(H[K]) to be the minimum over its bipartitions of the larger of the two induced independence numbers (empty parts allowed). Then ANY safe coordinated augmented split must satisfy

    psi(H[K]) <= r(K)   for every K subset O.

Consequently |K| <= 2 M(r(K)), where M(t)=R(3,t+1)-1. This follows directly by applying the triangle-free rank extremal definition to the two color classes. It is in general stronger than requiring alpha(H[K]) <= 2r(K).

If H obeys the deletion-critical inequality with cost d(s)=f(a)-f(a-s), then |D(K)|<d(s+1), s<a implies r(K)<=s. In particular if H[K] is vertex-Ramsey for a monochromatic independent (s+1)-set under every two-coloring, then this deletion bound rules out every coordinated signing. For any independent K, psi=ceil(|K|/2). More strongly, every (r(K)+1)-subset T of independent K contains a trace: I union T has size a+1 and exterior-independent, with its entire crossing trace in T. Thus the trace hypergraph restricted to K has a complete (r(K)+1)-uniform upper shadow, not merely a count of singleton witnesses. The result also holds with an arbitrary puncture Y as specified.

For K=O, D(K)=V-X and q(K)=|X|. This yields the necessary condition n-|X|-|Y| <= 2 M(a-|X|), valid for every safe coordinated split. Along a deletion-critical sequence of surplus at coefficient c>1/2, with n >= (c+o(1))a^2/log a, |Y|=o(a^2/log a) and |X|/a -> theta, the known upper coefficient 1 gives c <= 2(1-theta)^2 for theta<1. If theta=1, the bound M(a-|X|)=o(a^2/log a) follows from the same upper bound (also when a-|X| is bounded). Thus theta <= 1-sqrt(c/2). This complements the earlier split-side bound; it does not produce a new Ramsey upper coefficient.

## Exact singleton test and odd-cycle obstruction

For u in O, a singleton trace {u} survives iff q({u})=a. If it survives, removing u from its a+1 candidate leaves an independent a-set disjoint from D({u}). Conversely, choose such an a-set I when q=a; u must have an edge to I (otherwise H has rank >a) and that edge can only meet X. Hence I union {u} gives the required trace. This deals with stars of any size, not just single critical edges. In particular, |D({u})|<d(1) certifies a surviving singleton, even if every original one-edge witness meets Y.

This condition does NOT exhaust the pool obstruction. Take exterior C5 on vertices 0..4, and X={5,6,7}. Join 5 to {0,2}, 6 to {1,3}, 7 to {4}, with no other edges. Triangle-freeness follows because these three neighbor sets are independent. H has rank four: every nonempty independent exterior set has at most two vertices and blocks at least one X vertex; {0,2,6,7} attains four. For each u, removing its closed exterior neighborhood leaves an adjacent pair in the exterior, whose vertices each block at least one X vertex; rank on this remainder plus X equals three. Thus no singleton trace exists. Nonetheless q(O)=3, r(O)=1, and psi(C5)=2 because two cliques of size at most two cannot cover five vertices. The pool theorem rules out every coordinated coloring, although alpha(C5)=2=2r(O). This is strictly stronger than the independent-pool numerical rank condition at K=O. It does not rule out every edgewise signing.

More generally psi(C_(2k+1))=ceil((k+1)/2), k>=2. Any nonconstant partition gives color-induced disjoint unions of paths. The sum of their independence numbers is at least ceil((2k+1)/2)=k+1 since each path has independence number ceil(length/2). A constant partition has maximum k, which is no smaller than ceil((k+1)/2). Two consecutive blocks of k and k+1 vertices attain the bound. For even k this exceeds ceil(alpha(C_(2k+1))/2).

This is a finite vertex-Ramsey obstruction to coordinated splitting and an exact singleton criterion; it is not an asymptotic solution of Erdős 165. The new Lean module formalizes the pool lift and deletion-cost monochromatic capacity. The graph-level extremal corollaries and odd-cycle evaluation are mathematical proofs. The finite audits independently compare direct augmented graph rank to the pool inequalities and direct singleton witnesses.
