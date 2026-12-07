# A single outsider-pair budget for all frequent distances

Let m circle sites B and k disjoint other sites X form a planar set A with 1≤k≤m/2. The circular radius is r>0, and at most one outsider is its centre. Let F be the number of all realized distances of unordered multiplicity greater than m+k. For each noncentral outsider q, suppose at most I old chord lengths occur on its spokes to B. The complete set of outsiders need not have distinct radial coordinates. Put c=1 if a centre outsider is present and c=0 otherwise. Let c' be 1 precisely when c=1 and the centre radius r is frequent, and 0 otherwise. Then

    (k+1)(F−c') ≤ 2(k−c)I + k(k−1)/2.

To prove this, omit r if the centre outsider is present. For any other frequent old length at most m of its pairs are chords, so it has at least k+1 spokes or pairs internal to X. For any frequent new length there are no chords and at most 2(k−c) possible spokes. It therefore needs at least m−k+1≥k+1 pairs internal to X. Sum these requirements. Each given outsider pair has only one length, so the sum over both old and new has at most k(k−1)/2 such pairs. At each of the k−c noncentral observers there are at most 2I spokes assigned to old lengths, since two nonconcentric circles meet in at most two points. This proves the claim.

In particular 2F≤4I+k+1. If c=0, the sharper 2F≤4I+(k−1) holds. For any selected t≥1 observers with pairwise spoke-palette overlaps also at most I, the number R of actual global rare lengths therefore satisfies

    R ≥ ceil((m−1)/2) + Σ_i |S_i| − [t+binom(t,2)]I − c' − [2(k−c)I + binom(k,2)]/(k+1).

Here S_i denotes the full set of distances from the i-th observer to B. Rounding the last real bound up is valid. Picking the same site only once is necessary in this formula. In particular a noncentral outsider gives R ≥ m − I − c' − [2(k−c)I+binom(k,2)]/(k+1). One gains almost k/2 over an argument assigning a full outsider-pair budget to the old labels and a second full budget to the new labels. The B∪X spectrum may also have other rare lengths, so no exhaustivity claim is needed for the observed palettes.

CircleGlobalPopular.lean states the always-valid version where the palette erases r even when there is no centre, along with 2F≤4I+k+1. Its source uses actual Euclidean distances, the canonical unordered multiplicity, and the declared geometric overlap hypothesis. The 6,902 exact cyclotomic test configurations all satisfy the refined c' inequality; 1,455 attain equality. One has m=6, k=1, I=0, one frequent centre radius, and equality in 2F≤4I+k+1. These explicit finite checks are independent of the pending stock theorem check.
