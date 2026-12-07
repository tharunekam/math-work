# Signed dependences of marked predecessor signatures

Work at the fixed oriented support and selected cover of the generic positive-linear-perturbation reduction. Each smooth perturbed local minimum has positive definite Hessian. The marked opposite set and the incidence columns c_i of its outgoing neighbours are fixed along the minimizing sequence. On one side write F_ij for the total weight of selected middle vertices between i and j. In particular F_ij≥0, and F_ij>0 depends only on existence of a selected triple on the fixed positive support.

## Arbitrary finite numbers of rows and columns

For every nonzero real z with Σ z_i c_i=0, there must be a selected pair i,j with z_i z_j>0. Indeed take the variation z only on this side at one smooth perturbed minimum. All marked opposite outgoing masses are fixed by the incidence relation. All unmarked opposite residuals vanish in an open neighbourhood. The changed side's own residuals remain fixed because the opposite weights do not vary, and the added linear price has zero curvature. Thus the quadratic coefficient is exactly KΣ_{i<j}z_i z_j F_ij. Its strict positivity forces a positive summand. This uses generic positive definiteness at a perturbed point merely to infer existence of a face, which persists at the unperturbed positive limit. No positive curvature margin is assumed to survive the limit.

Fix a family H with no selected pair internal to H. The columns on H are linearly independent, since a dependence supported in H contradicts the preceding observation. Also no other occupied column lies in their nonnegative cone. Otherwise c_j=Σ_{i∈H}λ_i c_i with λ_i≥0 and j outside H would yield the variation z_i=λ_i and z_j=−1. All same-sign pairs lie in H. This strengthens the special disjoint-union observation in ACTIVE_DOUBLETONS.md and the disjoint-singleton combination in ACTIVE_COUNT_CAPACITY.md. It also applies to any particular rational circuit, with the conclusion that some pair of its equally signed coefficients belongs to a selected face.

Let Z_A be the first residual moment on this side. Whenever F_ij>0 its middle's marginal is at least p_i p_j and is at most 3Z_A/4. Therefore the columns with p_i>sqrt(3Z_A/4) satisfy both conclusions about H. More generally, every signed dependence supplies the inequality

    min{p_i p_j : i<j, z_i z_j>0} ≤ 3Z_A/4.

A stronger necessary condition keeps the actual eligible middles for each same-sign pair and uses their individual marginal allowances. The proof does not require that the middle be marked.

## Three opposite marks

The seven possible nonzero binary columns have 17 circuits up to overall sign and scaling. For example, c_3+c_5+c_6=2c_7 (binary labels 011,101,110,111). If all four labels occur, at least one pair among 3,5,6 has a selected middle and product at most 3Z_A/4. The doubleton/tripleton high-label consequence below does not depend on the executable circuit list.

If all three doubletons and the tripleton are occupied, all labels heavier than sqrt(3Z_A/4) have a common marked predecessor, and hence have combined weight at most one. Two disjoint such nonempty labels have an occupied union, contradicting c_i+c_j=c_union and the signed-pair rule. A pairwise intersecting family of nonempty subsets of a three-element set with empty common intersection must contain all three doubletons: it contains no singleton, and must omit each coordinate in at least one member. But the previous four-column relation forbids all three doubletons in the high family. This proves the common predecessor assertion for any of the eight choices of occupied singleton labels.

The deterministic diagnostic constructs every circuit by signed minors and compares against direct enumeration of short integer relations, whose entries in these 0–1 three-row matrices have absolute value at most two by the minor formula (two-row minors are bounded by one). It tests 11,536 coefficient assignments and all 2,186 occupied/high-set combinations on nonempty supports. Of these, 1,448 pass the signed-pair necessary condition. In all 196 surviving combinations with the three doubletons and tripleton present, a common predecessor exists. The empty high set is included. Run `node verify_signed_signature_curvature.mjs` and compare with signed_signature_curvature_receipt.json. SignedSignatureCurvature.lean isolates two finite-sum implications; their exact pinned compilation is pending.
