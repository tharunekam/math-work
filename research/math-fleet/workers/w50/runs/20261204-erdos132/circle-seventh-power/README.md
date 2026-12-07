# Signed angular differences and growth in the number of occupied radii

Let A be an n-site planar set and B the m≥3 sites on a specified circle of positive radius. Let s be the number of distinct positive radii about the same centre occupied by sites outside this circle. D counts positive distances in A and R counts positive distances of unordered multiplicity at most n. There is no restriction on n−m. Then

    ms≤4D   or   m⁸≤5390³ D⁷,
    D ≥ (m/40) min(s,m^(1/7)),
    R ≥ (m/40) min(s,m^(1/7)) − n/2.

This gives a polynomial finite bound in the number of outsider radii. The term involving n/2 is dispensable when only D is required. The argument below combines the signed angular lifts in the W50 polynomial bootstrap with the repeated-gap bound of the W50 concentric-circle note. It improves the earlier exponent 1/15 in this evidence branch, which paid for a three-fold angular sumset and controlled all frequent values. The direct finite frequency bounds from that argument remain applicable when the actual spoke and chord overlaps are known.

## Two signed spoke families

More generally, consider spokes from a noncentral site p to a positive-radius core of u≥1 points, and from a noncentral q to another core of v≥1 points about the same origin. The two unordered multisets of source and target radii must differ. Call I the number of common positive spoke values. The following estimate has no assumption that the observers align or that all angles are roots of unity:

    I ≤ 4 + 4·100^(1/3) (4D+2)^(4/3)/(uv)^(1/3).

Choose one realization in each family for each common label. The two principal angles α,β∈[0,π] satisfy cos β = a+b cos α, where b>0. Equality (a,b)=(0,1) would imply equal radius sums of squares and equal products, and hence identical unordered radius pairs. Both parameters increase with the underlying positive squared length. Split the selected angle pairs into four classes according to the two signs that fold the two relative oriented angles to α and β. At zero or π an arbitrary fixed choice suffices.

Within a class, take all u angles of the first core relative to its own pin, with the chosen orientation sign, and take their real representatives in [0,2π). Call these U. In this class α lies in U itself. Define V for the other pin in the same way, so β lies in V. Translate the horizontal coordinate by −U and the vertical coordinate by −V independently. Both sets of translated values have size at most M=4D+2. Indeed all real differences are in (−2π,2π); every angular residue has at most two lifts there. The residues U−U number at most 2D+1 because each chord of the first core fixes at most two oriented differences, and the zero difference is also allowed. The same argument applies on the second core. This reasoning works even if the two actual angle sets or the two pins are unrelated.

List the selected pairs of the class in order. If t≥3, each consecutive gap (h,k) has both entries strictly between zero and π. Any such gap occurs at most twice: putting z=cos(α+h/2) in the two cosine laws gives the quadratic

    (B₀²−C₀²)z² + 2A₀B₀z + A₀²+C₀²−1=0,
    A₀=a/cos(k/2), B₀=b cos(h/2)/cos(k/2)>0, C₀=b sin(h/2)/sin(k/2)>0.

Its coefficients cannot all vanish. Vanishing would give a=0 and B₀=C₀=1. The ratio of the last two equalities gives tan(h/2)=tan(k/2), hence h=k and b=1, contradicting unequal radius pairs. The map α↦cos(α+h/2) is injective on the allowable starting interval. The proof compares any two gap endpoints, so thinning to a sign class preserves the bound.

Write g=t−1. Each of the uv translated chains has sums of consecutive rank jumps at most M−1 in each coordinate. More than g/2 of its g edges have both rank jumps at most ceil(4M/g). The number of eligible edges in the entire grid is at most M²·ceil(4M/g)². Each grid edge has at most two preimages, since the gap recovers the starting index in at most two ways, and then its starting point fixes both translations. As g≤M, we obtain g³uv≤100 M⁴. Classes of size zero or one are immediate. A class with t=2 also satisfies this bound: there is only one gap with no repetition, even if one gap coordinate equals π. Adding the four bounds proves the displayed overlap estimate.

## Exact finite alternative

Now let both cores be the same m-site B and let the two observers be at different positive outsider radii. An observer pins at least m/2 distinct spokes. Also 3D≥m, since pinning one core site yields at least (m−1)/2 distinct core chords and m≥3. Thus the common spectrum of each two chosen observers has size at most I with

    I³ m² ≤ 220³ D⁴.

For the constants, 100^(1/3)<14/3 and 6^(4/3)<11. The common multiplicative factor D^(4/3)/m^(2/3) is at least 9^(−1/3), so the additive 4 is at most 9 times this factor. Since 4D+2≤6D, the coefficient 220 suffices. One can take I to be the largest observed intersection, with value zero when there is no pair.

Set t=floor(4D/m)+1. If s<t, then ms≤4D as claimed. Otherwise choose t outsider radii with one observer per radius. Bonferroni gives tm≤2D+t(t−1)I≤2D+t²I. The choice of t gives 4D<tm≤4D+m≤7D, and consequently 2D≤t²I. Multiply by m², use (tm)²≤49D², and cancel positive D to obtain 2m²≤49DI. Cubing and using I³m²≤220³D⁴ yields m⁸≤5390³D⁷. Finally 5390³≤40⁷, and D−R≤n(n−1)/(2(n+1))<n/2.

## Relation to existing fixed-density theorems

W50's earlier radius-pair theorem already proves R≥max((n+m)/2,3n/4)−Cδ whenever m≥δn and there is a noncentral site off the chosen circle. One occupied positive ring gives R≥n/2−Cδ, allowing a site at the centre. The later W50 three-quarter-power bootstrap replaces Cδ by an absolute additive constant once n is sufficiently large at that fixed δ. For example choose η=1/8 in its hypothesis m≥n^(3/4+η). The inequality δn≥n^(7/8) holds for every n≥δ^(−8), independent of which configuration attains the infimum at size n. Below the maximum of this threshold and the absolute N(1/8), a δ-dependent additive constant covers the finite sizes. The stated uniform infimum and its 1/2 and 3/4 leading constants therefore belong to those previous results.

For fixed δ and s=1, the earlier results also give the coefficient one for a circle with one noncentral outsider, including a sharp example. This note contributes the explicit finite polynomial tradeoff for a growing radial count, and the simpler two-spoke overlap with coefficient 220 in the equal-core case. It does not claim the previous fixed-density asymptotes as new.

## Source and verification scope

- W50 ac0d2cd5a243db4d2f6538b5910ffccaafbe0c34, notes/cocircular-polynomial-bound.md, uses independent signed lifts with the convex/concave incidence estimate found in Dwij Mehta's independently verified solution. The earlier bound includes an additional D²/(uv) term.
- W50 8ca6993a9a006f69b544e6b4b966c69638c7241c, notes/concentric-circle-spectrum-overlap.md, proves the repeated-gap quadratic and translated-grid count used here. The independent signs and their application after thinning avoid the sumset enlargement.
- W50 1b571686f2aea4290797f5e14bdeefa7d09f8aa3, notes/rare-distances-by-unordered-radius-pairs.md, gives the prior fixed-density conclusion with its full multiplicity convention. W50 264d1839f4b63fb413a76b54484bb49d530c049c, notes/three-quarter-power-circle-bootstrap.md and notes/stability-on-concentric-circles.md, gives the stronger density threshold and fixed-ring stability statements.
- This is a mathematical proof. The dedicated Lean source states the exact integer alternative with its incidence and cubic-overlap premises explicitly. Its own kernel job is tracked separately. The full Euclidean angular-to-integer chain is not represented by that arithmetic check.
