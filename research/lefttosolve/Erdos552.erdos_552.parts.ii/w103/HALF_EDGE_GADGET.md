# Deriving the prescribed-degree criterion from the perfect-matching theorem

The pinned Mathlib declaration `SimpleGraph.tutte` is the perfect-matching theorem. This reduction suffices for its use in the regularization argument. Let G be finite and simple, with degrees d(v). Fix integer demands 0≤f(v)≤d(v), including isolated vertices. In the regularization application f(v)=d(v)−k and k is the retained degree.

For each v make a set P_v of half-edges, one per incident edge of G, and a set Q_v of d(v)−f(v) dummy vertices. Inside each cloud join every P_v vertex to every Q_v vertex. For each original edge vw join its two opposite half-edges in P_v and P_w. There are no other edges. In any perfect matching, the d(v)−f(v) dummies consume different half-edges of v. The remaining f(v) half-edges must match their counterparts. Those crossing edges thus select an f-factor in G. Conversely, match the selected crossing edges of a given f-factor and use any bijection between the remaining local half-edges and the dummies.

## Normalizing a Tutte set

For any vertex deletion set Y in this gadget, write deficiency(Y)=number of odd residual components−|Y|. Restoring one vertex that meets at most two residual components does not decrease deficiency. In fact, if it meets m previously odd components, they are replaced (along with the even components met) by one component of order congruent to m+1 modulo 2. For m=0,1,2, the change in odd count is respectively +1,−1,−1. The size of Y falls by one.

Define a partition of the original vertices using the initial deletions. In the following cases restore the indicated vertices in any order consistent with the two stages for U.

* S has all its half-edges P_v deleted, whether or not any dummy survived. Restore all deleted dummies at v. They are isolated.
* T has at least one surviving half-edge and all Q_v deleted. Restore all deleted half-edges at v. Such a half-edge has only its external counterpart as a possible neighbor.
* U has at least one surviving half-edge and dummy. Restore all its deleted dummies and then its deleted half-edges. A newly restored dummy sees at most one component because an original surviving dummy joins the original surviving half-edges. A newly restored half-edge sees at most two components: all its dummies are connected via a surviving half-edge, and it has only one possible external neighbor.

These bounds remain valid when other clouds have already been restored. The resulting Y(S,T) deletes precisely the P_v for v∈S and Q_v for v∈T. Its deficiency is at least the original deficiency.

## Counting the normalized odd components

The surviving d(v)−f(v) dummies at each S vertex are isolated. The T-side half-edge of each S–T edge is also isolated. Each T–T edge supplies a two-vertex component. Each U cloud obtained by normalization contains at least one half-edge and one dummy, so is connected and has 2d(v)−f(v) vertices, of parity f(v). The U clouds follow exactly the components K of G[U], and each T–U edge adds one pendant vertex on its T side to the corresponding component. No T cloud joins two such components because its dummies are absent. Thus, with q_f(S,T) counting components K of G[U] with f(K)+e(K,T) odd,

    odd(gadget−Y(S,T)) = Σ_{v∈S}(d(v)−f(v)) + e(S,T) + q_f(S,T).
    |Y(S,T)| = Σ_{v∈S}d(v) + Σ_{v∈T}(d(v)−f(v)).

Subtracting yields q_f(S,T)−f(S)−Σ_{v∈T}(deg_{G−S}(v)−f(v)). Consequently, if every prescribed-factor cut inequality holds, then every gadget deletion set satisfies the ordinary Tutte inequality. Applying the perfect-matching theorem produces the f-factor. This is the standard Tutte construction; no priority is claimed. The graph-level gadget proof here remains a paper argument.

## Boundary cases and necessity

If d(v)=f(v)=0, its empty cloud falls in S and contributes zero. If f(v)=d(v)>0, its dummy set is empty; the classifier places this vertex in S or T, never U. Thus every U cloud in a normalized cut genuinely is connected. For pairs S,T chosen arbitrarily when a null cloud exists, the odd-count equality was not asserted; sufficiency only needs pairs produced by normalization. In the regularization boundary k=0 all dummy sets are empty, every opposite half-edge pair is an independent matching edge, and all original edges themselves realize f=d. Deleting them leaves the empty spanning zero-regular graph, also at N=0.

For completeness, necessity of every cut inequality follows directly from a prescribed f-factor F, including for arbitrary S,T with empty clouds. If K is a component of the vertices outside S∪T, use the degree sum of F on K. Modulo two,

    f(K)+e_G(K,T) ≡ e_F(K,S)+e_{G∖F}(K,T).

Every odd K thus contributes at least one selected edge into S or one unselected edge into T. Summing over K bounds q_f by e_F(U,S)+e_{G∖F}(U,T), with U the union of those remaining vertices. The quantity f(S)+Σ_{t∈T}(deg_{G−S}(t)−f(t)) equals this bound plus 2e_F(S)+2e_{G∖F}(T), where the last two terms count internal edges with multiplicity two. This gives necessity without any hypothesis on which clouds are empty.

In particular the graph-theoretic deduction from Mathlib's perfect-matching theorem is complete on paper for all finite simple graphs and all admissible integer demands. The formal bridge to Mathlib's graph and connected-component types remains open.
