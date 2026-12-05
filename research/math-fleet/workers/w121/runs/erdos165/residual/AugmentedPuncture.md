# Augmented puncture disjointness obstruction

Erdős 165, generation 11. Auxiliary rank-extremal mathematics, not an asymptotic solution or a claim of literature priority.

Let H be triangle-free of order n and rank a. Let Z be an independent puncture, W=V(H)-Z, G=H[W], and P_z=N_H(z)∩W. Put M(a)=R(3,a+1)-1 and s=M(a)-n. In particular s=0 for a rank-extremal H.

## Augmented puncture lemma

Take any triangle-free graph K on Z whose edges join only pairs with disjoint old neighborhoods P_z. Let F be H with the edges of K added on Z. It is triangle-free and alpha(F)≤a. For an independent A⊆W, take any K-independent R⊆Z with P_z∩A=∅ for each z∈R. Then A∪R is independent in F. Append s+1 mutually nonadjacent twins to F with neighborhood exactly A∪R. The resulting graph is triangle-free with M(a)+1 vertices and must contain an independent set of size ≥a+1. This set must contain at least one new twin because alpha(F)≤a. Its remaining vertices are I⊆W and J⊆Z-R, where I is independent in G, J independent in K and I avoids A and every P_z for z∈J. Since there are at most s+1 twins,

    |I|+|J| ≥ a-s.

Consequently, writing d(A)=a-alpha(G-A), we obtain the necessary condition

    d(A) ≤ s+alpha(K[Z-R]).                     (1)

The actual joint avoidance witness is stronger than this numerical corollary. The argument also works with an arbitrary feasible independent pool in place of the original puncture, and any order envelope M for triangle-free graphs of rank ≤a.

## Incidence disjointness matching and higher-chromatic constraints

Let C(A)={z∈Z:P_z∩A≠∅}. Let D be the graph on C(A) with edges between distinct z,z' precisely when P_z∩P_z'=∅. For any triangle-free spanning subgraph L of D choose K=L on C(A) and no other edges. The reserve R=Z-C(A) is then independent, and (1) gives

    d(A) ≤ s+alpha(L).                         (2)

This strengthens the localized incidence bound d(A)≤s+|C(A)| (take L empty): in particular a maximum matching of D with nu edges and the remaining isolated vertices has independence |C(A)|-nu. Thus

    nu(D) ≤ |C(A)|+s-d(A).

In a rank-extremal graph a full-local-deficit blocker d(A)=|C(A)| forces every two incident puncture neighborhoods to intersect. For deficit within t of full, the endpoints of a maximum disjointness matching form a vertex cover of D of size ≤2t, so all but ≤2t incident puncture neighborhoods are pairwise intersecting. (The statement also applies to the generalized deficit after subtracting s.) This is a pairwise intersection conclusion, not a common-neighbor conclusion.

More generally if a subset B⊆C(A) of q labels is pairwise disjoint, place on B a triangle-free graph of minimum possible independence number beta(q), leave C(A)-B isolated, and get

    q-beta(q) ≤ |C(A)|+s-d(A).

The known existence of triangle-free graphs with sublinear independence number implies that a near-full deficit with t=o(|C(A)|) excludes any linear-sized pairwise-disjoint subfamily. More generally (2) excludes any triangle-free spanning subgraph of D with rank below d(A)-s. This argument adds edges within the original puncture before an oversized graft, rather than assuming independent-reserve Hall alone captures the rank budget.

## Scope and next step

For deletion-critical witnesses chosen rank-extremal in RankExtremalGrafting.md, all of the bounds apply with s=0, but there is still no proof that sufficiently many high-deficit blockers have a disjointness graph with a large matching or a low-rank triangle-free subgraph. In particular the pairwise intersection condition does not itself imply a shared old neighbor. To close the root, a new argument must force a violation of these constraints (or a genuinely independent contradiction). The finite Lean candidate proves the augmented puncture joint-avoidance witness and numerical inequality. No OMA.answer, OMA.solution, or official root submission.
