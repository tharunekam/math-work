# Independent review of the regular-pentagon, seven-distance reduction

The seed consists of the five fifth roots of unity. Lengths below are squared. This review covers the reduction to a finite list of generic one-hit seed orbits and the elimination of the zero-hit and competing same-old cases. The final extension capacity of the finite list is outside the present review.

## Axes and the two old chords

The old lengths are a,b=(5∓√5)/2. Each seed symmetry axis already contains one seed vertex. An admissible extension has at most one further point on each of the five axes. If the origin is present, it occupies the second point on all five. Indeed every perpendicular bisector of a chord is one of the axes, and every axis bisects a chord. A point off the axes therefore has five distinct positive lengths to the seed. A 16-site extension has at least six such points besides the seed.

Two distinct old lengths to two distinct centers already occur together at a seed vertex. After normalizing the center where the length is a to ζ⁰, it suffices to place the other center at ζ¹ or ζ², up to reflection. The witness is ζ⁴ in both cases. The second possible circle-intersection point is the reflection of this witness in the line of the two seed centers. The reflected point is 1+ζʲ−ζʲ⁺¹, for j=1 or 2. At j=1 it is collinear with ζ⁰,ζ³, and at j=2 it is collinear with ζ¹,ζ². The exact determinants and specified radii are checked by foundations.py. This excludes every new admissible point that meets both old lengths.

## Radial moments and spectrum types

Write R=|q|², and let a spectrum mean the multiset of five lengths from q to the seed. The constant Fourier coefficient of (1+R−qZ⁻¹−conj(q)Z)ʲ times five is its j-th moment for 1≤j≤4. No nonzero exponent in that power is a multiple of five. The result is 5 times the respective polynomial

- 1+R
- 1+4R+R²
- 1+9R+9R²+R³
- 1+16R+36R²+16R³+R⁴.

At order five the only additional contributions are −5(q⁵+conj(q)⁵). Thus identical spectra of two nonzero points determine R by the first moment and cos(5 arg q) by the fifth. They lie in one dihedral orbit.

Suppose a spectrum replaces one entry c by d≠c. Its new radius is S=R+(d−c)/5. The second moment gives R=(3c+2d)/5−2. Substituting this in the third and fourth moments gives two necessary polynomial equations in c,d. In my independent elimination their resultant in d is a nonzero factor times 25c²−135c+151. Interchanging c,d implies that both roots are used, so the two exchanged entries are exactly 27/10±√5/2. Neither is an old chord.

The fully checked Lean theorem PentagonResearch.old_distance_swap_unique is a polynomial corollary. Its first four moment functions are the expressions just derived with their common factor of five. Its hypotheses require equality of each reduced moment (subtracting cʲ on the R side and dʲ on the S side), together with the unit-pentagon chord equation c²−5c+5=0. Its conclusion c=d therefore forbids a nontrivial exchange involving an old value. This implication holds for real R,S,c,d without a geometric realizability assumption. Source SHA256 1e8f1a6492feda1d38a7a9f28f0aa3faaaa897702f82ad4ec73c41e1f9400865. The checker receipt SHA256 faf0c9799b737a8ae9e7d7cdd5629f02a6c9b3d9e9a4afdd3f60338c7ca162f2 records successful Lean 4.33.1 checking, with propext, Classical.choice, and Quot.sound. The geometric interpretation, distinctness, and extension cardinality are supplied separately.

There are at most five fresh lengths. A generic zero-old spectrum fills all five, and any generic one-old spectrum in the same set would exchange one of them for an old chord. This mixed case is impossible. Two distinct generic one-old spectra with the same old chord would exchange two fresh lengths, since both choose four from at most five. The exchange theorem fixes their two R values as 7/10±√5/10. With old center fixed at 1 and the square length c specified, the Cartesian first coordinate is (1+R−c)/2. Reflection identifies the two possible signs of the second coordinate. At c=b one radius is nonphysical. At c=a the two resulting spectra fail to agree after exchanging the required entries. The interval comparison in same_old.py uses full bipartite perfect matching and therefore does not reject an equality merely because multiple intervals overlap. Thus there is at most one type per old hit and at most two generic one-old orbits in total.

## All generic points have zero old hits

At least six members of one free D5 orbit are selected. Every element of D5 maps some selected point to another, because two subsets of size six of its ten labels intersect, equivalently S⁻¹S is the whole group. Thus the whole orbit's length palette is realized. In particular, aR and bR are in the seven values consisting of the old pair and the pinned spectrum.

For R≠1, at most one of aR,bR is old. When one is old, the ratio R is fixed and the other length arises at a seed center. The remaining reflection across that center's axis leaves the full spectrum invariant. When both are pinned, they arise at distinct seed centers. Normalize the first to 1 and the second to phase 2π/5 or 4π/5 by rotation/reflection. The two distances then determine both Cartesian coordinates as affine functions of R, and consistency with |q|²=R gives a quadratic. generic_zero.py enumerates both exact-radical branches, discriminant signs and the removal of the analytically handled R=1 root. Three physically retained nonunit branches each give at least 12 distinct squared lengths. The interval count selects a family of disjoint closed intervals by greedy earliest right endpoint, a certified lower bound.

For R=1 all points of the generic orbit are on the unit circle, at rotations of phases ±θ. Write C(φ)={2−2cos(φ+2πj/5)}. If a reflected orbit has phases 2θ in (π/5)Z, the generic hypothesis rules out 2θ in (2π/5)Z, and its palette includes 4. This exceeds the old and pinned palette since that palette contains no diameter. Otherwise C(2θ) has five distinct entries and is disjoint from the old pair. It must equal C(θ). Its fifth moment gives cos(10θ)=cos(5θ), hence cos(5θ)=−1/2 by genericity. The seed and full orbit consist of all 15 vertices of a regular 15-gon. Their seven chord lengths are already the palette. At least one axial point would be required to attain size 16.

On a seed symmetry line, write an axial point as real r after a pentagon symmetry. Its distances to the seed at 1 and ζ, contained in the real cyclotomic field K=Q(ζ₁₅+ζ₁₅⁻¹), differ by r(2−ζ−ζ⁻¹), so r∈K. Every positive 15-gon chord is a nonsquare in K. Indeed with η=e^(πi/15)∈Q(ζ₁₅), the square of ηʲ−η⁻ʲ equals the negative of the relevant chord. If it were a square in K, i would belong to Q(ζ₁₅), impossible because [Q(ζ₆₀):Q]=16>8. In particular (1−r)² cannot be an allowed positive distance to the seed point 1. This also treats r=0. A seed symmetry rotation can align any of the five axes with the real axis, including negative coordinates.

## All generic points have one old hit

At most two orbit types accommodate the at least six generic points. At least three selected points lie in one D5 orbit. Three points from two pentagon phases cannot form an equilateral triangle: their arguments modulo 2π/5 would need three distinct residues (120° has order three modulo 72°). Their edges use at least two lengths. The basic palette made from the two old lengths and the pinned lengths of one generic point has exactly six values, leaving room for at most one other. Thus one orbit edge length equals a member of this basic palette. The seven possible nontrivial orbit lengths from q are aR,bR and the five distances to rotated reflections. Transitivity ensures every orbit length is in this list for any choice of q in the selected triple.

generic_one.py rationally parametrizes each fixed old circle (one for a and one for b), includes its vertical direction separately, and solves all 7 by 7 length equalities. In the real basis (1,ζ), ζ²=Tζ−1 for T=(√5−1)/2. All nonvertical directions are (1,v), and norm 1+Tv+v² is positive. The basepoint ζ^(c-index+1) itself is already a seed. The norm polynomial over Q obtained by multiplying a numerator by its √5 conjugate contains all real roots in the physical embedding. The root filter only eliminates an interval if its physical numerator has a certified strict sign. Testing the existence of two other orbit elements spanning a triple with at most seven observed lengths is a necessary condition. Accidental degeneracies can retain candidates. They cannot invalidate a discarded branch. Finite residual processing was pending when this review was saved.

## Independent replay

From research/pentagon_d7, I ran python foundations.py, python generic_zero.py, and python same_old.py, separately piping each to sha256sum. All outputs matched the author's corresponding checked-in JSON byte for byte.

| Program | Source SHA256 | Replayed JSON SHA256 |
| --- | --- | --- |
| foundations.py | 00ca9d21a51dda6312ff4df42226d2b49101d9da3e281d94b71ef71574a95d1d | 173240b6cc12311d9086baee94ad9e6e2f2be1420e805f01e303db71db3a5b1a |
| generic_zero.py | 0207aeb7229812cd890804fda90aa8215f35f5ebe626e5686a26b7bcc0dc4f36 | 4d0ec2ab15a962918dae7817499d96e8dae99c9b53715a1a9dd30465df096f6c |
| same_old.py | c1d2ed6c9004269307d8f7d5527ae6753e36f0d4e2266fa385807765668a0c6a | ac84eb4d38efbd1264c08c56a581c02a68f9b491b1f2dd927c8be7ca61480507 |
