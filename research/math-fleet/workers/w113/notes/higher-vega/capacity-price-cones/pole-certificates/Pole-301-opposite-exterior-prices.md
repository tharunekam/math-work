# Opposite exterior prices on the full closed Vega16 pole region 301

Throughout this original region a physical half has unordered energy at most **7347928217/375000000000** times the square of total mass. This is less than **49/2500**. A smaller six-prism certificate gives the bound 44314927423/2250000000000, below 197/10000.

Use the physical groups, exterior independent sets I,I′, prices rᵢ,r′ᵢ and normalized deficit R from `Pole-301.md`. The group capacities tᵢ satisfy tᵢ≤R and p=∑tᵢ≥2R. The complementary deficit is R′=p−R. For any two groups i,j their combined capacity is at least R and at least R′. Also the union of Gⱼ and the two opposite hexagon sites belonging to a different group i is independent, so

    r′ᵢ ≤ 2/5 − max_{j≠i} tⱼ − rᵢ.

There are twelve directed physical selectors. Choose exterior side I or I′, keep all of one group i, and fill the outstanding mass from a distinct group j. If the chosen side has deficit d and prices cᵢ, the energy is at most tᵢcᵢ+(d−tᵢ)cⱼ+tᵢ(d−tᵢ). On I use the actual prices. On I′ substitute the displayed independent-set upper bounds. A thirteenth selection uses the scaled Wagner-core half, of cost at most R maxᵢ rᵢ+2R²/25. The earlier Wagner estimate alone gives at most 287/15625 for R≥7/50, from the increasing margin (12R−1)(8R−1)/50.

It remains to consider 1/10≤R≤7/50. Reindex the actual groups by increasing bᵢ=1−tᵢ/R. Their three-dimensional parameter simplex has vertices (0,0,0), (0,0,1), (0,1/2,1/2) and (1/3,1/3,1/3). For fixed R the price vector lies in 0≤rᵢ≤m=2/5−2R and ∑rᵢ≤a=1/2−R, with 2m≤a≤3m. On a prescribed order of the three prices, list them in descending order. The six possible vertices are (0,0,0), (m,0,0), (m,m,0), (a/3,a/3,a/3), (m,(a−m)/2,(a−m)/2) and (m,m,a−2m). These follow by cutting the ordered cube’s tetrahedron by its sum plane. The maximum price in the Wagner formula is now a fixed coordinate. Every one of the thirteen responses is affine in these prices, so a common mixture bounding all six vertices also bounds every actual price vector of that order.

On each parameter prism the source specifies positive integer probabilities, allowing zeros for unused policies. The total response at a price vertex has degree at most two in R and degree at most two on the b-simplex. Exact midpoint polarization computes its three interval and ten simplex Bernstein coefficients, so each prism uses 180 exact upper controls. Each split bisects either the true R interval or a genuine tetrahedron edge. Nonnegative Bernstein coordinates imply that the largest upper control bounds the mixed response throughout the prism. Some actual policy then attains at most the mixed bound.

The independent checker verifies all six price orders, 20 parameter prisms and 3,600 rational bounds. The largest polarized response is 7347928217/375000000000. The earlier six-prism source instead applies the uniform eligibility cap to the Wagner price and tests ten vertices of the unordered price polytope, for 1,800 rational bounds.

Run `python3 verify-pole-301-opposite-prices.py pole-301-opposite-selector-cover.json pole-301-ordered-opposite-selector-cover.json` from this directory.
