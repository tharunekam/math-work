# Ordinary review: conditional localizer certificate obstruction

**Verdict:** the complete proof in `upper/conditional-localizer-certificate.md` is correct, including its stated scope. This review does not use the finite LP table as evidence for any universal claim and makes no Lean/kernel claim.

Reviewed source SHA-256: `d6138129e635ebfe9f5e5e70064095eb1145050f85d3a1cc2df684f8091a1f61`.

## Exact algebra and combinatorics

The weighted localizer expansion accounts for endpoint repetitions through the pair coefficient `P(a,b)` and for three distinct positions through `C(a,b,c)`. No multiplicity is lost at arithmetic progressions.

For the diameter-weighted dual, the real-line identity for the span of three points gives the displayed expression for `2(F_full-S_z)`. Each omitted-tail term satisfies `|j-z|+|D-j-z| >= |D-2j| >= D-2j`, including indices above `D/2`. Summing proves the required load bound. Nonnegativity of all weights is exactly what permits replacing each load by `S_z`.

The pair/triple weighted sums and their ratios are correct. In particular, retaining endpoint pairs yields the coupled bound `B >= (D-1)/4 + q/2`.

The arithmetic-progression correction is also exact. With `m=floor(D/2)`, its diameter sum is `m(m+1)(3D+1-4m)/3`. Its ratio to the total row load is `1/4` for even `D` and `1/4-3/(4D(D+2))` for odd `D`. Therefore the admissible-triple class obeys `B >= (D-2)/4+q/2`, with the stated additional positive odd-diameter term.

The pair-floor estimate `q <= 4B/D` is valid. A harmless optional refinement is `q <= 4B/(D+1)`, since each endpoint row contributes to at most one pair while every interior row contributes to at most two. This refinement is not needed for the conclusions of the reviewed version.

## Limitation and scope

For `D>=3` and `k>=2`, the displayed upper bound (17) follows with the correct inequality directions. Its right side tends to `2c^2/3` when `k/sqrt(D)` tends to `c`. Hence every scalar certificate in this particular class is satisfied for each sufficiently large parameter with any fixed `c<sqrt(3/2)`. In particular it cannot exclude `sqrt(D)+O(D^(1/4))`.

This is a proved limitation of **independently flattening** the triple coefficients, pair coefficients, and row costs to uniform extrema. It is not a limitation of the full localizer hierarchy, a construction of a feasible pseudomoment model, a solution of either side of Erdős 30, or an obstruction to using position-sensitive information together with other constraints.

The finite LP values and the apparent `(D-1)/3` optimum are explicitly unproved diagnostics and are not used by the argument. That separation is correct.
