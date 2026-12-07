# Rare distances from an arbitrary subset of an odd regular polygon

Let A be a finite planar set with n sites. Suppose j≥5 of its sites comprise B on a rotated, translated and scaled regular polygon of odd order q. The order q may be arbitrarily larger than j. Write R for the number of positive distances realized by between one and n unordered pairs, and ℓ for the number of distinct positive chords inside B. Distinct B-neighbors at any fixed chord from a fixed vertex occur in at most two directions, so 2ℓ≥j−1. If j>q/2 all (q−1)/2 possible positive chords occur.

**Uniform finite bound.** Put g₀ equal to the least positive integer with ℓ≤1+(g₀−1)(4g₀+2), equivalently ceil((1+sqrt(4ℓ+5))/4). If R≤1 then
$$
 n ≥ 2·ceil(j²g₀/(2j+8(g₀−1)))−2.
$$
Consequently when j≥16, j³≤16(n+2)² is necessary for a counterexample. Thus every configuration with j³>16(n+2)² and j≥16 has two rare distances. If j>q/2, the exact bound uses ℓ=(q−1)/2. With only j known, taking ℓ=ceil((j−1)/2) gives a bound independent of q. For example any 101 vertices of ANY odd regular polygon force two rare distances in every planar extension through 359 sites. Any 1009 such vertices suffice through 11,601. The exact guaranteed range is asymptotic to at least j^(3/2)/sqrt(8) for arbitrary such B as j grows.

**Many rare lengths.** If j²≥8(n+j), then
$$
 R ≥ (j−1)/2 − 16(n+j)²/j² .
$$
In particular a positive-density subset of an odd regular polygon forces at least j/2−O((n/j)²) rare distances, even with arbitrary other sites. The leading constant 1/2 in the j-only estimate is attained on an odd regular polygon with no additional points.

## Geometry and counting

Normalize the circle supporting B to center zero and radius one, with B⊆G=μ_q. Classify every noncentral site of A by the action z↦xz or z↦x conjugate(z), x∈G. Let g≥1 be the number of occupied classes, including the class G. Each class consists of at most two ordinary rotation cosets. Choose one actual noncentral site per class. No zero observer is included.

**One pair of ordinary orbits.** Consider two nonzero radii r,s and fixed phases of two rotation cosets. On a pair of sites, squared distance is r²+s²−(Bx+C/x), x∈G, BC=r²s². Equality to an old chord gives an old trace Y=2−r²−s²+Bx+C/x. Set a=2−r²−s². After three distinct matched offsets, interpolation at those offsets puts a,B,C in the odd cyclotomic field. Its automorphism σ raising every q-root to its square satisfies σY=Y²−2. All matches are roots of the polynomial
$$
 (B²−σB)x⁴+2aBx³+(a²+2BC−2−σa)x²+2aCx+C²−σC.
$$
When a≠0 the cubic coefficient is nonzero. When a=0 the middle coefficient is 2BC−2. Its vanishing would force r²+s²=2 and r²s²=1, hence r=s=1. Thus unless both radii are one, there are at most four matching offsets and at most four old values. For pairs within one ordinary rotation coset of nonunit radius, the only bank is r²(2−T), where T ranges over x+x⁻¹. The affine three-trace lemma lowers the old-value count to two. On the unit circle an old length has degree at most two in the whole unit-circle subset, at all phases.

**Which lengths can be popular?** In a nonbase dihedral class, the actual internal pairs have at most one ordinary internal bank up to conjugation, plus a possible bank between the class's two conjugate cosets. They can spoil at most 2+4 old values. With the base class G, the two possible banks are exchanged by complex conjugation and yield the same distances, so at most four further old values can be spoiled. Between two other dihedral classes the four possible ordinary banks form at most two conjugate pairs, hence cost at most eight values. Unit-unit pairs need no charge. Any old length d outside these lists has only edges within the entire unit circle and possibly edges from the center to the shell of radius d. The old length d cannot be one, since a unit chord would require a sixth root of unity. The two contributing vertex sets are disjoint. The unit-circle edges number at most the number of unit sites, and the central edges number at most the number of sites on the radius-d shell. Thus d is rare. In total
$$
 \ell ≤ R+10(g−1)+8·binom(g−1,2)=R+(g−1)(4g+2).
$$

**How many classes can be occupied?** Each chosen representative supplies j directed distance observations to B. For any one representative, the ordered coincidence count within its row is at most 2j, since the observer is noncentral. Distinct representatives with equal radii are in different dihedral classes and have disjoint spoke spectra by the equal-cosine criterion. For unequal radii the established odd-order five-term torsion bound gives at most eight ordered cross coincidences on the full G, hence also on B. This exact result and its proof are independently archived in e93f213d3ab6d13eb58b5e2033ca47a4d833b5c0 and ab582131fe009571b6339e256600aeaef7ab80ff. Include zero as a possible value since a representative may itself belong to B. Writing D for the number of positive observed lengths and Z=D+1, Cauchy–Schwarz for the jg measurements gives
$$
 j²g ≤ Z(2j+8(g−1)).
$$

**Elimination.** With R≤1 the pair budget gives Z≤floor(n/2)+1, and the old-chord count gives g≥g₀. The quotient g/(2j+8(g−1)) is nondecreasing for j≥4, proving the exact threshold. Since 2ℓ≥j−1, failure forces j≤8g²−4g−1 and hence sqrt(j)≤3g. For j≥16 we also have sqrt(j)≤j/4. Therefore (2j+8(g−1))sqrt(j)≤8jg. Cauchy gives j sqrt(j)≤8Z≤4(n+2), yielding the simple cubic inequality.

For the many-length conclusion it suffices to take R<(j−1)/2. The unrestricted elementary palette budget D<R+floor(n/2) implies Z≤(n+j)/2. The hypothesis j²≥8(n+j) then gives j²≥16Z. From Cauchy, (j²−8Z)g≤2Zj and hence g≤4Z/j≤2(n+j)/j. Using (g−1)(4g+2)≤4g² in the old-chord estimate proves the displayed bound.

Normalization is a similarity and preserves the original rare multiplicities. Membership in a finite odd regular polygon is equivalent to saying, after normalization by any marked vertex, that all angular ratios between marked sites are roots of unity of odd order. The finite least common multiple of their orders is odd. The bound does not assert that an arbitrary set with many concyclic sites has such arithmetic angle relations.

## Verification and attribution

This is an ordinary proof combining the W50 trace-doubling quartic with the fleet's independently proved eight-coincidence theorem and a new count of noncentral dihedral classes. The half-polygon assumption was removed by counting distinct old chords actually realized in B. Native verification of the component sources is tracked individually; this file does not record an accepted kernel verdict for the combined theorem or for the unrestricted canonical root.
