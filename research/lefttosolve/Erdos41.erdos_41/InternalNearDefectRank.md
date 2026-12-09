# Internal near-defect rank of every cubic finite B3 row

Erdos 41, w48, 2026-12-09. Written mathematics. This combines the safe-difference-of-grid-trials argument of CanonicalNearTripleRank.md with enumeration and JointRecordRankEntropy.md. The older canonical proof needs a lexicographically least viable row, small gaps removed, deadline slack and possibly triple witnesses outside the shell. Here a near-full-rank conclusion holds for **every** finite cubic-diameter B3 row using only its own triple words, at considerably larger scales. No extension, rank monotonicity during perturbation, slack, or minimality premise is needed.

## 1. Perturbation fibres

Let a_1<...<a_n be integers whose unordered triple sums with repetition are unique. Let V be an n-by-d integer matrix of site displacement rows v_i with ||v_i||_1<=B, B>=1. For H>=1 take trials z in [0,H]^d, put R=H+1, and consider a+V(z-z0). Define the near-defect matrix A_H with rows c V, where c is the signed multiplicity vector of any two different three-site multisets (repetitions allowed) on these n sites with

    0<|c dot a|<=6 B H.

All these discrepancies are nonzero by B3. Each row has l1 norm <=6B. Let r_def be its rational rank and choose any independent spanning rows w_1,...,w_{r_def}. Each w dot z takes at most 1+H||w||_1 distinct integer values. Thus there is a fibre F of the map z -> (w_l dot z)_l of size at least

    |F| >= R^d / product_l(1+H||w_l||_1).                  (4)

Choose any z0 in that fibre. For every z in F all near discrepancies are preserved exactly, because cV is in the span of the w_l. All other nonzero discrepancies exceed 6BH and cannot vanish under a move with each site displacement of absolute size <=BH. Hence all trial words a+V(z-z0), z in F, are genuine B3 on index multisets. Their sites are distinct (a singleton equality padded twice would contradict index uniqueness). They need not retain their original order. All resulting integer sets lie in the interval [a_1-BH,a_n+BH], of N'=a_n-a_1+2BH+1 sites.

The number of distinct B3 sets in this interval is at most exp(K (N')^(1/3)) by the published B_h enumeration theorem used in JointRecordRankEntropy.md. Translating the interval to [1,N'] preserves equality of all fixed-length sums. The new point is bounding how many trial vectors can yield the same set, without the n! loss of forgetting the order.

## 2. Order-free bound from signed record labels

Choose any collection E of signed records of length <=3 on distinct original slots, and a basis B_site of the rows v_i covered by these records. Write s for their rank, C for the product of the role capacities of the basis sites as in JointRecordRankEntropy.md (C<=3^s), and M for the number of possible joint label vectors of E over the entire trial box. Translation by the fixed base point z0 changes the affine constant, not the size M. All output words in the fibre have distinct sites, so the joint target decoding and minor argument of that note give, for every fixed resulting B3 set S, at most C M R^(d-s) trial vectors. Compare the enumeration upper bound on |F| with (4):

    s log R <= K (N')^(1/3) + log C + log M
                + sum_l log(1+H||w_l||_1).              (5)

This is an exact real logarithmic inequality for each finite B3 row and every choice of V and E. In particular the last sum is <=r_def log(1+6BH). If the label matrix of E has rank t and bounded row l1 norms <=3B, then M<=(1+3BH)^t. In a cubic-sized physical interval with B fixed, s,t<=n and R tending to infinity, (5) implies

    r_def >= s-t-O_D,B(n/log R)                         (6)

whenever N'<=D n^3. Negative lower bounds can be replaced by zero. To obtain the error explicitly use log(1+6BH)<=log R+log(6B), log(1+3BH)<=log R+log(3B), log C<=s log3, and r_def<=n. The estimate in (5) can be much better if the joint label palette M is small for a different reason. It is valid regardless of how the sites and deformation groups interleave.

For example partition the n sites into g groups, each containing >=2 slots, with arbitrary shape and no size comparability. Use one integer translation parameter per group, so V is the group-indicator matrix, B=1, d=g. A fixed oriented pair difference within each group is invariant (M=1) and identifies its two ordered endpoints in every resulting B3 set. These g pairs give s=g, C=1. Hence

    r_def >= (g log(H+1)-K (N')^(1/3))/log(1+6H).

For span <=D n^3, H<=n^3, this is g-O_D(n/log(H+1)). Thus every partition with g >> n/log H forces an asymptotically full rank **compressed** near-defect matrix on its group translations, independent of ordering, gap sizes, minimality and whether the original is a prefix or a separated finite donor. In particular this holds on every partition into bounded-size groups (sizes at least 2) at polynomial scales H through n^3. The general version also covers independent group translations plus shared nuisance modes with a small joint label palette.

## 3. Every individual-site rank, using allowed inversions

Take V=I_n and B=1, so d=n. For any fixed B3 set S arising from the fibre, each trial vector is determined by its assignment of the sorted sites of S to the original n slots. If original i<j become inverted after perturbation, then a_j-a_i<=2H (strict inequality actually holds). Let d_i be the number of later original sites within distance 2H of a_i and P=sum_i d_i. An allowed permutation of the n output sites is encoded injectively by its Lehmer code: the number of later output sites smaller than the output at slot i. That digit lies between zero and d_i. This remains valid when assignments interleave arbitrary groups. Thus for each S the number of trial vectors is at most

    Pi = product_i (1+d_i) <= (1+P/n)^n                 (7)

by AM-GM. There is also the bound Pi<=2^P since 1+d<=2^d. There is no n! loss unless the close-pair graph itself is complete. Applying (4) and enumeration now yields

    rank_Q A_H >= (n log(H+1)-K (N')^(1/3)
                    - min(P log 2, n log(1+P/n)))
                   / log(1+6H).                        (8)

Here A_H uses only actual pairs of internal triple words with discrepancies 1..6H in absolute value. Ordinary B3 implies uniqueness of all positive pair gaps, by cancellation and padding; hence P<=2H for every finite row, without any lower mass premise. If span<=D n^3 and 1<<H<=n, N'=O_D(n^3) and the loss in (8) is O_D(n) in the numerator. Consequently

    rank_Q A_H >= n - O_D(n/log(H+1))                  (9)

uniformly for **every** such finite row. In particular at discrepancy width 6n there are n-O_D(n/log n) independent internal near-triple multiplicity forms. The same statement applies to any n-site rank shell of diameter O(n^3), even a translated or adversarially selected shell. This is stronger in scope than near-full rank on a canonical infinite row with slack and possible exterior witnesses. It does not assert that the defect vectors are independent over all fixed finite characteristics.

If the entire B3 parent is hypothesized to have fixed cubic height, the existing centered positive-gap bound (902436d1f5df6c3bc96f33a286783a513618cecf) gives P=O_D((H+1)^(2/3)) for *every* n-site subrow, since its internal pairs are also genuine parent pairs. Inserting this in (8) improves the allowed H for (9) to H<=n^(3/2) (any fixed constant multiple also works). For H=floor(n^beta), 3/2<beta<=3, N'=O_D(n^3) and (8) gives

    rank_Q A_H / n >= 1/3+1/beta-o_D(1),

because log(1+P/n)<=(2beta/3-1)log n+O_D(1). This is a conditional improvement for actual infinite bounded-cubic parents, not a claim about arbitrary finite rows whose earlier prefixes have no cubic lower mass. The unconditional compressed group estimate in Section 2 still applies through H=n^3.

## 4. Intrinsic deficiency and the modular check

For V=I_n every signed difference vector has coefficient sum zero, so the rank is at most n-1 (global translation). The near-full rank bound is consistent with that exact null direction. It is a bound on rational rank, not a proof of uniqueness of the actual row or of a lower bound on cubic price beyond every constant.

A rank-r witnessing minor of the site-wise matrix has determinant <=(3 sqrt(2))^r by Hadamard: each positive and negative multiplicity sum is <=3, so the squared row norm is <=18. The same norm bound holds for group-indicator projections (positive/negative totals can only cancel). By integer Smith normal form the drop to rank r_p over F_p implies p^(r-r_p) divides the determinant; thus r_p>=r(1-log(3 sqrt(2))/log p). For p tending to infinity, near-full rational rank in (9) therefore implies near-full modular rank as well. For general bounded V use row norm <=6B and the corresponding bound. This is the same determinant argument as the canonical note, now applied to an internal finite system.

The uniform estimate has a real limitation: many near equalities among *different* triples with small nonzero discrepancy are consistent with B3, and need not give an exact equality. Neither the rank bound nor the enumeration argument forces such defect systems from different shells to yield an incompatible integer relation. It does not solve all budgets, and does not license an upstream root proof. The benefit is a stronger necessary discrete input with no canonical minimizer or slack assumption and without external witnesses. In subsequent cross-scale work one can choose all near relations inside each prescribed finite block rather than drawing them from uncontrolled distant sites.

## 5. Verification

The companion exact checker enumerates internal triple words, constructs the near-defect matrices, tests integer-rank elimination and independent-row fibre counts, deforms every point of tested largest fibres, checks true B3 and ordering ambiguity, and checks invariant group-pair decoding. It also includes deliberately sparse rows with genuine large rank deficits to show why a diameter hypothesis and the enumeration cost in (8) cannot be dropped. These are finite native checks only; the asymptotic rank estimates rely on the previously independently audited published B3 enumeration theorem, not a new pinned Lean proof. The existing NearTripleDeformation.lean kernel result covers the signed preservation logic in the earlier setting; it does not verify the new enumeration or inversion argument.
