# Disjoint blocker pools: join capacity and forbidden union-deficit patterns

Generation 9, Erdős 165 auxiliary work. The exact Ramsey root is still open. This argument uses rank-extremal punctures, not an occupancy conjecture.

Let H be triangle-free with independence number a and order M(a)=R(3,a+1)-1. Remove a puncture Z of order z to leave G. For any union U of neighborhoods in G write d(U)=a-alpha(G-U). Independent neighborhoods A_i have individual deficits d(A_i). A finite multiset of such labels P is called feasible if every nonempty submultiset J satisfies |J| <= d(union J). This is exactly the independent-clone capacity criterion in UnionBlockerGrafting.md. The following refinements permit edges between clones.

## 1. Complete join of two feasible pools

Suppose two multisets P,Q of independent neighborhoods are individually feasible and every P-neighborhood is disjoint from every Q-neighborhood. Repetitions within a pool are allowed. Attach a complete bipartite graph with sides P,Q, assigning each gadget vertex its corresponding neighborhood. Mixed triangles are impossible by the two disjointness/independence conditions. Every nonempty independent set of gadget vertices is wholly on one side, so its union deficit is at least its cardinality. The whole graph has rank at most a. Extremality gives

    |P| + |Q| <= z.

More generally the bound is z+M(a)-|H| without rank extremality. This bound retains exact union deficits rather than replacing a side by clones of a single blocker. In particular for q pairwise disjoint positive-deficit neighborhoods, if q>z, any feasible subfamily has size at most z-1: a feasible subfamily of size z plus a remaining singleton contradicts the join inequality.

For z=2, any pair A,B with d(A),d(B)>=1 and d(A union B)>=2 is feasible. If C is positive-deficit and disjoint from both A and B (A,B may overlap), the path with endpoints A,B and center C gives an impossible three-vertex graft. Thus whenever such a C exists,

    alpha(G-(A union B)) = a-1.

The equality uses monotonicity and the individual positive deficit. For a pairwise disjoint positive-deficit family of at least three labels, all pairs have this equality.

For z=3 define a graph D on a pairwise disjoint family of positive-deficit neighborhoods by putting an edge ij iff d(A_i union A_j)>=2. Every edge is a feasible two-label pool. Two vertex-disjoint edges would give a complete bipartite four-vertex graft, so D has matching number at most one. Choosing the endpoints of any edge gives a vertex cover of size at most two. Apart from at most two exceptional labels, EVERY pair has joint avoidance rank a-1. More precisely, D is empty, a star (possibly with isolated vertices), or a triangle plus isolated vertices: if two incident edges xy,xz exist, any edge not incident to x must be yz; then all edges must belong to that triangle.

For z=4 the same D is C5-free, even for non-induced cycles. Indeed, use the complement of a chosen five-cycle as the gadget (it is another five-cycle). Its independent sets have size at most two; all its independent pairs are edges of the chosen cycle in D and hence have sufficient union deficit. This yields an impossible five-vertex graft. The elementary counting bound below implies at least a fifth of the pairs have rank a-1 if q>=5. The usual extremal C5 theorem improves the asymptotic lower fraction to 1/2-o(1) as q tends to infinity. No assertion is made that any of these small fixed puncture properties is new in the literature.

## 2. Counting low-deficit unions for growing punctures

Take q>=z+1 pairwise disjoint independent neighborhoods, each of deficit at least d>=1, and any fixed triangle-free gadget K of order m=z+1 and independence number t. Label its vertices injectively using the q types. Every assignment gives an oversized triangle-free graft, so it has an independent set of size >a. Its gadget part J is nonempty and has s=|J|<=t. Its old part avoids the union of the s labels and has size >=a-s+1. Each label has individual deficit at least d, so s>d. Thus EVERY injective assignment contains an independent J with

    d+1 <= s <= t,   d(union of assigned labels of J) <= s-1.

For each s write i_s(K) for the number of independent s-subsets of K and B_s for the number of s-subsets of the q types with union deficit <s. A uniformly random injection sends any fixed J of size s to a uniform s-subset of the q types, exactly. Count the witnesses in each assignment; their number is at least one. Taking the expectation proves the exact inequality

    sum_{s=d+1}^t i_s(K) * B_s / binom(q,s) >= 1.

In particular some s in this range has B_s/binom(q,s) >= 1/(sum_{j=d+1}^t i_j(K)). The assertion is impossible if t<=d. For z=4 and K=C5, t=2, d=1, i_2(K)=5, giving the elementary one-fifth bound mentioned above.

For growing z, the already-established triangle-free Ramsey lower bound supplies a triangle-free K on z+1 vertices with t=O(sqrt(z log z)); take an induced subgraph of a sufficiently large witness. Since sum_{s<=t} i_s(K) <= sum_{s<=t} binom(z+1,s) <= (t+1)(z+1)^t, for some s<=t the fraction of s-unions with deficit <s is at least exp(-O(sqrt(z)(log z)^(3/2))). At z=Theta(log a) this is a^{-o(1)}. This estimate is uniform in q provided q>=z+1. It is a constraint on the joint ranks of many disjoint blockers; it says nothing about blockers with overlapping neighborhoods or the number of maximum independent sets witnessing the avoidance.

The new structural direction is to relate these abundant low-deficit unions to deletion-critical large independent layers. One would need a proven incompatible lower bound on their joint deficits. Neither random-looking heuristics for maximum sets nor the present counting inequality establish that lower bound. No sharp upper coefficient, OMA.answer, OMA.solution, or prize filing is claimed.

## Formal scope

DisjointBlockerPools.lean implements the finite small-bad-union theorem for arbitrary admissible gadgets, the two-pool complete join bound, and the precise three-label path obstruction, using a standalone copy of the previous finite graft construction. The counting inequality and matching/C5 deductions are mathematical arguments above, not yet Lean declarations. Pinned compilation and the three-axiom audit must succeed before describing the Lean candidate as checked.
