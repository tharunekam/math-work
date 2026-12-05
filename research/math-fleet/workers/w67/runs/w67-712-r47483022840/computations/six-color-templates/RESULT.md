# The six-color tetrahedron bound

The maximum edge density of a tetrahedron-free triple template on at most six colors, with arbitrary nonnegative real color weights summing to one, is **5/9**. A balanced cyclic three-color template attains the bound. This settles the six-color template calculation. The unrestricted density in Erdős 712 remains open.

## Reduction to a finite computation

Count every admitted ordered triple with weight equal to the product of its three color weights. A fixed template gives a symmetric cubic on the compact simplex. If it exceeds 5/9 anywhere, it does so at a maximum. The verified five-color bound eliminates a maximum with a zero weight. The heavy-color argument in the tournament-template notes applies to *every* valid template and eliminates a maximizing weight of at least one third. Thus all six weights would be positive and strictly below one third. At an interior simplex maximum each one-color slice has the same value as the cubic. This follows by differentiating toward the corresponding unit weight vector and using symmetry and homogeneity.

Every template can be extended on the same labels until adding any missing word would make a tetrahedron. Two independent censuses, starting respectively with the repeated words and with the distinct-color words, agree on all 41,138 fully maximal representatives, their stabilizers and their 29,099,574 labelled realizations. A direct four-multiset check also verified the obstruction to each of the 1,157,355 possible single-word additions to the representatives.

The rescaled weight vector belongs to the hypersimplex Δ(3,6). Its 66 standard simplices have six integer generators each. The finite check covers all 2,715,108 representative–simplex pairs.

## Certificate rules

The primary checker certifies 2,669,471 pairs by evaluating the symmetric cubic gap on generator triples, with positive subdivisions where needed. Each remaining pair has an explicit separate certificate. Its terminal rules are as follows.

* A legal five-color quotient, or an edge of the simplex along which one endpoint is at least as good, reduces the problem to the established five-color bound. For colors p and q, writing u and v for their weights, let L be the coefficient of the secant gap divided by 3uv(u+v). The coefficient of xₖ in L for k outside the pair is the sum of the two repeated-word indicators ppk and qqk minus twice the indicator pqk. At p and q the coefficients are respectively minus the indicators ppq and pqq. The polynomial identity follows by expanding the cubic on a line of constant u+v. Nonnegative L ensures at least one endpoint has density at least that of the original vector. A nonnegative, nonzero combination of such linear forms that is nonnegative on the whole cone certifies that at least one pair works there.
* For each positive color i, the stationary slice is the quadratic Tᵢ(x)=Σⱼₖ Aᵢⱼₖ xⱼ xₖ, and it equals the score at the supposed maximum. A signed integer combination of 5(Σx)²−9Tᵢ(x), with strictly positive sum of multipliers, must be negative there if the score exceeds 5/9. Nonnegative contractions of that combined quadratic on every pair of cone generators exclude this possibility. Negative individual multipliers are permitted because the slice values are equal.
* Interior splits replace two rays by their sum, once on each side. The union of the child cones is the parent. A terminal cubic certificate directly verifies the ordinary trilinear signs.

The independently replayed primary trees have 4,831,886 leaves and 2,162,415 splits. The separate verifier closed all 45,637 residual pairs. Its 340 splits use 37,880 stationary quadratic certificates, 6,331 local mixtures of curvature forms, 1,207 global pair reductions, 552 quotient certificates, and seven direct cubic leaves. It checks integer signs, exact mask images, strictly positive totals for signed combinations, complete partition coverage, and the absence of duplicate cases. The proof uses the five-color native result, the compact-simplex stationarity argument and exact finite arithmetic. The entire six-color result has not yet been checked by the Lean kernel.

Run `node verify_complete.mjs .` in this directory to replay the primary and supplementary certificates. The census and its independent replay have their own scripts. The geometric decision tree and its independent checker verify all 396 leaf inequalities and all 2,376 affine-coordinate identities for the 66 cones.
