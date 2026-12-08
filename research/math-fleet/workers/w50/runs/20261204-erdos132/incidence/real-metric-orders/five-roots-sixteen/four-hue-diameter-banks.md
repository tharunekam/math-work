# Excluding four abundant hues in each of the three banks

This argument works for every population n. Use the joint characteristic-two fifth-root place and the diameter/singleton partition of nineteen-projections.md. Suppose all three banks have four hues. Every tile then has at most ten doubled digits and a tile whose twelve hues collectively have more than 12s edges must have all sixteen digits occupied and precisely ten doubles.

## Injectivity on the upper partners of disjoint diameters

Normalize a physical diameter P,Q to (0,0),(1,0). Every other disjoint diameter crosses its segment, so it has one upper and one lower endpoint. Distinct upper diameter endpoints must have distinct distances to P. Indeed suppose U,V have the same radius r from P and have 0<V_y<U_y. Their abscissas are positive (use the disk about Q), so equal ordinates on that circle would already give the same point. Let R=(r,0) on the segment PQ and let Z=(1−t)R+tU with t=V_y/U_y. Strict convexity gives |Z|<r. Thus Z and V have equal ordinates and V_x=Z_x+δ for some δ>0. For the diameter partner C of V, the disk about Q gives 2C_x≥|C|²>0. The circle identities yield

    |V−C|²=(1−t)|R−C|²+t|U−C|²−2C_xδ<1,

since U and C are sites and R is on PQ. This contradicts the choice of C. The same result holds at Q and in the lower half-plane.

At each doubled digit every bank consequently has at most four doubled neighbors. Of all 65,535 nonempty T masks satisfying these three degree bounds none has more than ten digits; exactly 528 have ten. Since twelve abundant hues need more than 12n cross edges, at least one tile has more than 12s. A tile of s≤25 has at most s(s−1)/2≤12s. Thus this tile has s=26, C=all sixteen, t=10.

## Recovering every residual axis from the four neighbors

Whenever double i sees four other doubles in a bank, take their four *upper* endpoints relative to its diameter. Each pin sees each of the four true hues exactly once by the injectivity just proved. Hence the sum of the four squared distances to one pin equals the sum to the other pin. Divide the difference by the common first-variation scale from nineteen-projections.md and reduce. For a fixed old axis the first variation is additive in d in characteristic two in all depth cases. The sum of the four present offsets is exactly the fifth missing offset d₀, since the five in a bank sum to zero. Therefore the first variation at d₀ vanishes. Every allowed ten-double mask has such a four-neighbor observer. The unequal-depth monomials and the equal-depth case κ outside H have no nonzero zero, leaving the normalized P(d,u)=d⁴u+du⁴.

In the 528 candidates, impose P(d₀,uᵢ)=0 for every missing fifth offset. Exactly 48 remain and each of their ten axes is uniquely determined among the five elements of H. These tests only use the physical upper endpoints to get the sum. Their choices within each doubled digit do not change the leading difference.

## Two fixed physical centers and at most six allowable axes

Call a bank distinguished here if it contains a doubled pair with distinct nonzero first variations p,q. The four leading values a,a+p,a+q,a+p+q are all different, so they account for all four true hues. Within this bank equal first-variation residues identify actual squared lengths. For a doubled pair in this bank with p=q, both opposite pairs of actual cross lengths agree; the two physical diameters have the same midpoint as proved in twenty-one-concentric.md.

For each of the 48 surviving masks, two banks are distinguished. Joining every p=q pair of either bank gives two connected components of five doubles apiece. In each of the two banks all ten double digits occur as endpoints of edges with p,q distinct nonzero, and each of these edges crosses the two components. These facts are checked on every labeled mask. The two component centers M₁,M₂ are distinct: concentric diameters have equal opposite cross lengths and cannot give four distinct hues.

Fix either distinguished bank. Write m=M₁−M₂ and represent endpoints of its mixed diameters as M₁±v and M₂±w. Their four measured squared distances are exactly its four distinct true hues. The difference of the two row sums of the 2×2 distance table is 8m·v. Its column counterpart is −8m·w. Consequently for each incident old diameter axis its absolute projection onto m can take only the three absolute differences obtained by partitioning four prescribed values into two unordered pairs, divided by 8. Every half-diameter has length D/2. For m≠0 a fixed absolute projection allows at most two unoriented axes of that fixed length. Thus at most six distinct axes can be incident. The ten disjoint physical diameters have ten distinct axes: distinct parallel segments of maximal length would yield a longer cross distance. This contradicts the measured incidence on all ten digits.

Run `node four-hue-diameter-banks.mjs` to reproduce both enumerations, the unique axes, and the two center components for all 48 masks. Together with uniform-bank-counts.md this leaves only (3,3,3) in any putative one-rare example admitting this phase reduction. This is a conventional proof with an executable finite portion; it has no complete stock Lean grade.
