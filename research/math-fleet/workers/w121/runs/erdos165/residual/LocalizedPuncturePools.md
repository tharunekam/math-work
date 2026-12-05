# Localized puncture capacity and incidence Hall constraints

Generation 10, Erdős 165 auxiliary work. This is a necessary structural constraint on rank-extremal witnesses, including the deletion-critical ones selected in RankExtremalGrafting.md. It does not determine the Ramsey asymptotic constant or claim literature novelty.

## 1. A feasible reserve localizes the order budget

Let H be triangle-free of order n and rank a, Z a puncture of z vertices, G=H-Z with old vertex set W, and M(a)=R(3,a+1)-1. Write b=M(a)-|W|=z+M(a)-n. For a family of independent neighborhoods P_j in G (repeated labels permitted), define d(U)=a-alpha(G-U). A pool J is feasible if each nonempty subpool L satisfies |L|<=d(union_{j in L} P_j).

Let T be an independent subset of Z whose old neighborhoods Q_t=N_H(t) intersect NONE of the P_j. The Q_t pool is feasible: for any T' subset T, any independent old set avoiding their union can be extended by T' in H, so its size plus |T'| is at most a.

Use the complete bipartite graft between the proposed pool J and the reserve pool T (keep the old graph G; attach each new gadget vertex to its label). There is no mixed triangle because P_j and Q_t are disjoint and each label is independent. Every independent gadget set lies on just one side. The right side is feasible by the previous argument. Thus if

    |J| > b - |T|,

the graft has order greater than M(a), and its rank must exceed a. An independent set of size >a must have a NONEMPTY gadget part on the LEFT, yielding L subset J, L nonempty, with

    d(union_{j in L} P_j) < |L|.

Equivalently, every feasible proposed pool has |J|+|T|<=b. Unlike applying the global puncture budget z, the reserve can consume all but a small local portion of the budget. This argument works also for a non-independent puncture Z, provided T itself is independent.

## 2. Incidence Hall theorem

For each label let C_j={t in Z : N_H(t) intersects P_j}, and for a subpool L let C(L)=union_{j in L} C_j. Choose T to be a maximum independent set of H[Z-C(L)]. If J is feasible so is every L subset J. Therefore

    |L| + alpha(H[Z-C(L)]) <= z+M(a)-n.                 (1)

In particular if H is rank-extremal and Z independent, this simplifies EXACTLY to

    |L| <= |C(L)|    for every L subset J.

By Hall's marriage theorem there is an injection j -> t_j from the entire feasible clone pool into the puncture such that t_j is adjacent to some old vertex in P_j. This applies to arbitrary overlapping or repeated labels. No assumption on distribution of maximum independent sets is used.

Taking a single label A with d(A)=r and using r clones gives d(A)<=|C(A)|. More generally if all union deficits dominate the sum of prescribed multiplicities on every subcollection, each prescribed copy can be assigned a distinct incident puncture vertex. This is a weighted Hall necessary condition on any proposed additive-deficit mechanism. It is not a sufficient condition for feasibility.

For arbitrary Z, (1) is the corresponding independent-reserve inequality. For non-extremal H with independent Z, |L|<=|C(L)|+M(a)-n, the usual Hall deficiency condition (at most that many unmatched clone vertices).

## 3. Localized full-deficit simultaneous avoidance

Suppose a common reserve T is available for a nonempty family of labels and r=b-|T|<=a. Suppose each individual deficit is at least r. For any family with q<=r+1 distinct indexed members, use r+1 copies, representing every member at least once. The oversized graft has a bad union L on the left. Every nonempty L of size <=r is feasible because it contains a label of deficit at least r. Thus the bad union must contain ALL r+1 copies, and

    alpha(G-union P_j) = a-r.

The lower bound comes from the oversized witness (integer rank at least a-(r+1)+1), and the upper bound follows from any individual label. The singleton case in particular forces its deficit to be exactly r. If H is rank-extremal and Z independent, take C subset Z of size r and T=Z-C. Any independent labels whose incidence sets are all contained in C satisfy this conclusion whenever their individual deficits reach r. Hence even a puncture of logarithmic size has exact (r+1)-wise joint avoidance at every much smaller common incidence support of size r. For r=1, two positive-deficit labels supported on the same puncture vertex have joint avoidance rank a-1, irrespective of z.

For any family with all incidence contained in C and arbitrary deficits, every feasible subpool has at most |C| labels, and any |C|+1 labels force a nonempty low-deficit subunion. This is independent of pairwise disjointness of labels.

## Remaining obstruction

A sharp Ramsey bound would need to show that in the deletion-critical rank-extremal witnesses there is a puncture and an explicitly constructed feasible pool violating (1), or some other contradiction. The earlier large independent layers do not by themselves imply additive union deficits or small incidence supports. These necessary conditions make no assertion that such a pool exists. No OMA.answer, OMA.solution, new prize filing, or root acceptance is claimed.

## Formal scope

LocalizedPuncturePools.lean reuses the finite sum-type graft construction and proves localized_bad_union, localized_pool_bound, and localized_full_deficit. The Hall injection and arbitrary-puncture corollaries are mathematical deductions from these theorems. The candidate needs its pinned Lean compilation and three-axiom audit before it can be described as kernel verified.
