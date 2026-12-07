# Two new one-polygon spoke lengths for every order m ≥ 7

Let H=μ_m, let w be unit with w²∉H, and let p be a noncentral point off the unit circle. At least two distinct distances from p to H fail to occur among the old distances of H∪wH. This uses no spokes from p to the second polygon. The order threshold is sharp: on the regular hexagon choose p=3/2+i√3/2, at angle π/6 and norm √3. The squared spokes are exactly 1,4,7, each twice. The first two are old internal squared lengths and the last exceeds every unit-circle squared distance, for every w.

Suppose there were at most one new label. Any fixed radial distance to p hits H at most twice by circle intersection. Enlarge its sites to two arbitrary distinct marked holes. The other m−2 sites have internal or cross old labels. For each integer k≥2 coprime to m, the two palettes capture at most 2k and 4k sites respectively by the coprime-diamond proof (ab582131fe009571b6339e256600aeaef7ab80ff, certificates/polygon/coprime-diamond.md). Thus m≤6k+2. If 7∤m take k=7. If m=7t and m>56, one of t±1 is ≥2 and coprime to 7t, giving a contradiction. Checking orders through 56 leaves 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 24, 30. The new Lean module formalizes this argument and the exact two-hole census.

Rotate so one marked hole is at index 0 and call the other index y. Consider any other site i with a cross label. For each generator z^d, gcd(d,m)=1, rotate i to zero and reselect the cross-polygon representative so this first cross label has offset zero. The heptagon packet implements this step explicitly and the proof is valid for every cyclic order. If neither i+d nor i+2d is a hole, their two old labels specify a verified row of the fourth-site table. Immediate center/unit/phase exclusions forbid that row even before any further spoke is used. Otherwise each recorded fourth site separately forbids every old label, by a characteristic-zero dual certificate. Hence ALL fourth-site indices of that row must be holes. Three distinct fourth sites cannot be covered by two holes. For each one- or two-element fourth-site subset keep its actual indices. For every primitive d, either a hole hits one of the next two anchors, or one of those retained subsets is wholly covered by holes at offsets d times the subset. This criterion depends only on the cyclic group. It introduces no assumption of symmetry of p.

For m=7,8,9,10,12 the required maximum number of internally matched sites is established by an exact independent special-purpose calculation. If there are three such hits, rotate one to index zero. For the other two indices i,j and each of their three assigned internal squared labels, solve the two linear difference equations for Dp and D·conj(p) in ℤ[ζ_m], where D is the nonzero three-anchor determinant. Check the original squared-distance equation, remove the center and unit circle, and test all m actual sites. The resulting maximum numbers of internal sites are respectively 2,3,4,3,6. All anchor counts and all surviving masks are archived. The normalized mask always includes zero, so rotation changes none of these maxima. All other orders use the simpler coprime 2k bound.

| m | Maximum cross sites outside the two holes | Internal cap | Maximum covered, with both holes |
|---:|---:|---:|---:|
| 7 | 0 | 2 | 4 |
| 8 | 2 | 3 | 7 |
| 9 | 1 | 4 | 7 |
| 10 | 0 | 3 | 5 |
| 11 | 0 | 4 | 6 |
| 12 | 1 | 6 | 9 |
| 13 | 1 | 4 | 7 |
| 14 | 1 | 6 | 9 |
| 16 | 6 | 6 | 14 |
| 18 | 4 | 10 | 16 |
| 20 | 2 | 6 | 10 |
| 24 | 2 | 10 | 14 |
| 30 | 1 | 14 | 17 |

Every final bound is strictly smaller than m. The 9,013 selected fourth-site choices cover 252,209 complete old-hue exclusions using signed algebraic witnesses. New arities 13 and 20 include every normalized triple. The earlier complete characteristic-zero baseline is pinned in the receipt; the new verifier independently rechecks newly requested positions both by full Sylvester determinants and integral Bézout identities. The finite grid argument and the exact conventional proof currently have separate native verification states.

Run `node verify.mjs` in this directory with the two sibling arithmetic source directories intact. The native workflow independently checks the order cutoff and cyclic counting theorem.
