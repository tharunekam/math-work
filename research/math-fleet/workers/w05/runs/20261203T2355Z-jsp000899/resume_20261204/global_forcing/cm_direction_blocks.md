# Prime-power quotients of the doubled direction group

Assume the unit branch of the [CM direction theorem](cm_unit_directions.md): after normalizing an actual edge to endpoints 0 and 1, all nonzero complex differences of the n general-position sites are units of a CM field L and all their doubled directions δ(u)=u/conj(u) belong to its root-of-unity group of order M. Fix p^a dividing M with p prime and let m=M/p^a. Color each segment by its doubled direction modulo the subgroup μ_(p^a), giving at most m colors.

In every triangle, if two of its edges have the same quotient color, then all three do. In fact the two doubled directions are distinct by no three collinear, and their quotient has nontrivial p-power order. The integral triangle lemma in the CM theorem says the other two pairwise quotients have the same p-power order. Thus for each color, adjacency including equality is an equivalence relation on the sites. Its nonsingleton equivalence classes span monochrome complete subgraphs.

If all sites form one monochrome complete subgraph, its color is the identity because the chosen baseline has doubled direction one. Every site is then in Q(ζ_(p^a)) by the two-anchor formula in the CM theorem. All differences remain units there. For p odd the roots of unity in this field have order 2p^a, and for p=2 their order is a power of two. The equal-spoke prime-power argument therefore shows every pin sees each length at most twice.

Otherwise fix any nonsingleton monochrome class B of quotient color c and choose an outside site x. The edges from x to B cannot have color c. Furthermore, if x had the same quotient color c' to b₁,b₂ in B, the triangle rule would imply the edge b₁b₂ also has color c', forcing c'=c. Hence these |B| edges have distinct colors other than c, proving |B|≤m−1. Through each pin there are at most m classes of this type, contributing at most m−2 other sites each. We have proved the alternative

    every pin sees at least floor(n/2) distances, or n≤(m−1)^2.

In particular the full global conclusion holds for arbitrary-degree CM-unit sets when M=4p^a with p an odd prime: either the pinned bound holds outright or n≤9, already settled by the unrestricted finite theorem. The same counting gives n≤25 outside the pinned alternative when M=6p^a. The quotient colors in this proof are directions; they are not the positive distance colors counted in the conjecture.
