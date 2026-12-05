# Logarithmic activation and robust connectivity of the reference support graph

This is a deterministic auxiliary restriction for the still-open exact Erdős 165 root. It uses the previously established deletion comparison, the finite maximum-set exchange argument, and the known upper coefficient 1. No full asymptotic equivalent is claimed. The elementary forced-matching modification and Hall argument carry no priority claim.

## Exact one-step activation

Fix any finite simple graph H and a maximum independent set S of size a. Define

    g(x) = a - max{|I| : I independent, x ∈ I},

for x outside S. For a support edge xu, u∈S, let rho_S(x,u) be the least r such that the edge is in E_{S,r} (the active exchange graph in NearMaximumExchangeComponents.md). Then

    g(x) <= rho_S(x,u) <= g(x)+1.                       (1)

The first inequality follows from the definition of activity. For the second choose a largest independent set I containing x and a Hall injection f from I\S to S\I. The vertex u is not in I, since ux is an edge. If f(x)=u, the matching already contains the edge. Otherwise, if u is not used, reassign x to u. If u is used by y≠x, delete y from I, restrict the matching to the remaining outside vertices, and reassign x to u. The new matching covers every outside vertex of the new independent set, and all its images lie in S minus that independent set. Its deficit is at most g(x)+1. This does not require triangle-freeness or deletion-criticality.

The increment one cannot be omitted even for triangle-free graphs: on the path 3–0–1–2 take S={0,2}, x=1 and u=0. The only maximum independent set containing 1 is {1,3}, and matching 1 to 0 would leave 3 with no available image. Thus g(1)=0 but rho_S(1,0)=1.

## Deletion-criticality forces every support edge to become active at logarithmic slack

Assume the deletion comparison (DC) from CriticalSubgraph.md. Write f(a)=c a²/log(a) for a≥3, with fixed c>1/2 and an increasing extension to smaller integers. For any independent set T, put b=alpha(H-N[T]). The largest independent set containing T has size |T|+b. Consequently (DC) gives the exact inequality

    f(a)-f(b) <= |N[T]|.

In a triangle-free graph every degree is at most a, so for a single vertex x, |N[x]|<=a+1. Hence b>a/2 for sufficiently large a: otherwise the difference of f is of order a²/log(a), too large. On [a/2,a], f' is bounded below by a positive constant times a/log(a), so a-b=O(log(a)). On the now shorter interval [b,a], the derivative is uniformly (2c+o(1))a/log(a). Therefore

    a-b <= (1/(2c)+o(1)) log(a),

uniformly in x. Since g(x)=a-b-1, (1) gives rho_S(x,u)<=a-b for every support edge, uniformly in every maximum S. For every fixed eta>0 and sufficiently large a, set

    r = ceil((1/(2c)+eta) log(a)).

Then E_{S,r} is exactly the spanning bipartite support graph with all H-edges between S and V(H)\S. It stays equal to that graph at all greater slack. This is a useful limitation on the earlier active-component route: any strict distinction between active and full support edges is confined to O(log(a)) slack in potential deletion-critical counterexamples.

More generally, for independent seeds T with t=|T| and t log(a)=o(a), the same derivative argument uses |N[T]|<=t(a+1) and yields a-b<=(1/(2c)+o(1))t log(a), uniformly along such sequences with t≥1. The resulting large independent extension contains every seed vertex simultaneously. This is a worst-case extension estimate rather than an occupancy assertion.

## Reference cuts need mixed outside vertices, even when actual crossing edges are abundant

Let T be a nonempty proper subset of S, w=|T|, and let P(v)=N_H(v)∩S for v outside S. Each P(v) is nonempty. Partition the whole vertex set as follows:

    A = T ∪ {v outside S : P(v)⊆T},
    B = (S\T) ∪ {v outside S : P(v)⊆S\T},
    X = {v outside S : P(v) meets both T and S\T}.

Then alpha(H[A])=w and alpha(H[B])=a-w. In fact any independent set in A can be extended by S\T, since no vertex of A is adjacent to a member of S\T, and S is maximum. The other identity is symmetric. This proof allows arbitrary actual H-edges from A\S to B\S.

Write delta_s for the minimum order of a deletion reducing independence number by at least s. Deleting A∪X leaves B, and deleting B∪X leaves A, so the exact inequalities are

    |X| >= max(delta_w-|A|, delta_{a-w}-|B|).

For a deletion-critical graph, delta_s>=D_a(s)=f(a)-f(a-s). If U(s) is a valid triangle-free order envelope at independence number s, this implies

    |X| >= max(D_a(w)-U(w), D_a(a-w)-U(a-w)).          (2)

Notice the distinction from CriticalCutExpansion.md: this is a cut in the reference support graph. We do NOT assume A and B are anticomplete in H. The independent reference set on the deleted side is sufficient for the rank bound on the remaining side.

Taking s=min(w,a-w), the uniform estimates established in CriticalCutExpansion.md give

    |X| >= [2c-(c+1)s/a-o(1)] a s/log(a).

In particular, for each c>1/2 this is positive for every 1≤s≤a/2 when a is large enough, uniformly in T and S. Thus the full support graph is connected: every nontrivial partition of S has a common outside neighbor between the two parts, and every outside vertex has a neighbor in S. Moreover the same uniform minimum argument used in CriticalCutExpansion gives

    min_{1≤s≤floor(a/2)} (D_a(s)-U(s)) >= (2c-o(1)) a/log(a).

Consequently deleting fewer than (2c-eta)a/log(a) outside vertices, for any fixed 0<eta<2c, still leaves the support graph connected for all sufficiently large a. This is connectivity against outside-only deletion; it is not a bound on vertex connectivity after deleting S vertices.

Combining (1) and (2), at the logarithmic slack above the active exchange graph is connected and robust against outside-only deletions. The previously derived macroscopic active-component necessity is therefore automatic at the mesoscopic and macroscopic slack scales. Any successful component strategy must use finer internal structure, or operate at slack below the activation threshold; it cannot derive the upper Ramsey coefficient solely by decomposing the active graph at large slack.

## Independent finite audit and Lean scope

The accompanying activation audit enumerates all labelled triangle-free graphs of orders zero through six, including all maximum reference sets. It computes extension ranks by independent-set enumeration and deletion ranks by an independent vertex-mask dynamic program. Forced-edge activity is checked by a direct search over independent sets and injective assignments of their outside vertices, not by the proof of (1). It tests the exact rank identities and the reference-cut inequalities before using any asymptotic estimate.

SupportConnectivity.lean contains the finite one-step activation, active-member implication, rank-deletion inequality with the weakened reference-only anticompleteness hypothesis, and independent seed extension lemma. NearExchange.lean also repairs the explicit subtype elaboration and attached-finset cardinality failures reported by the pinned compiler for the earlier candidate. These are research modules, not OMA.solution. Treat them as candidates until the pinned compiler and axiom audit have succeeded. Neither the finite audit nor these partial formal lemmas proves the exact cash-prize root.

Next: use support-graph internal expansion and the independent seed extension bound to test whether a near-maximum independent set can be forced to include representatives from many disjoint supports without accumulating a leading-order deficit. The original Ramsey root remains open.
