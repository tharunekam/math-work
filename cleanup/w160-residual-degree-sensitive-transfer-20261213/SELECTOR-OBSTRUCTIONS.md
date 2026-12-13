# W160: exact obstruction points for affine selector catalogues

2026-12-13. Scoped continuation of PR #813. Preserve original graph, capacity and selector authorship. This is an obstruction to a particular method, not to the registered conjecture.

For each triangle, all 27 original assignments give feasible affine halves U_s(x). At a rational point x, if every diagonal slack 1/25-B(U_s,U_s) is strictly negative, no original affine assignment succeeds there. No nonnegative energy mixture of the 27 assignments can succeed there either. Therefore *no* subdivision into leaves using only those assignments or nonnegative mixtures of their slack matrices can certify the whole triangle, regardless of depth or weight ratios. This is an exact obstruction, not a finite search timeout. If furthermore every pairwise bilinear slack 1/25-B(U_s,U_t) is strictly negative, then every convex combination of the U_s fails: expand the quadratic with nonnegative product weights whose sum is one. Independently blending the three feasible halves at each original vertex yields precisely the convex hull of the 27 full assignments at fixed x, by expanding products of the three sets of blending coefficients (and conversely by taking the marginals). Thus this stronger test rules out all continuous vertex blends at that point, not just the 13 tested options. It does not rule out other feasible halves or local selectors not drawn from these vertices.

## Exact sample

On the 804 triangles remaining after the weighted and subdivision witnesses, test all 153 points of the scaled barycentric denominator-16 grid until the first obstruction to the original catalogue. Physical barycentric coordinates are given by the stored positive scaled denominator products normalized by their sum; this is the positive diagonal change of variables in SUBDIVIDED-TRIANGLES.md. For each original obstruction, recompute all 27 diagonal slacks directly from the original graph edges and compare exactly with matrix evaluation, and compute all 351 off-diagonal slacks directly. Also evaluate all 2,197 expanded finite-blend assignments at that same point. The first original obstruction is not necessarily a blend obstruction; no claim of exhaustive blend obstruction search.

- 94879 grid tests, 399 triangles obstructed for every original assignment/energy mixture/subdivision.
- 399 of those witnesses also obstruct every finite expanded blend assignment.
- 399 obstruct all continuous vertex blends by the pairwise bilinear test.
- 405 triangles have no original obstruction on the tested grid; this does not prove their coverage.
- 876603 exact expanded point evaluations. Direct original diagonal checks: 10773. No discrepancies.

BLENDED-TRIANGLES.md separately tested all 1,744,680 new affine assignment combinations across the 804 triangles and found zero new whole-triangle certificates. No change to catalogue lower bound 17,142,234 or registered baseline 991/1006. The new exact obstruction classification is intended to avoid futile deeper subdivision/mixture searches. Both verifiers added to the existing hosted replay; owner review pending.
