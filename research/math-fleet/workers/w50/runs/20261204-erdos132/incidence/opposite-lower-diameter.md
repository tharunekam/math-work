# Opposite lower residue palette: closing the anisotropic diameter case

Independent ordinary continuation of 6a47fbe89f8bd92542dce51d4c90cfadadf5c72a. Foreground generation 3 remains protected. Reconcile the previous two-fiber reduction: the stronger binary partition argument at 2f0f5390409b0c2d93d744c39a90a58cf6170740, attribution correction 7122657ac8c3a7f2f685540ae22562bafaf918cd, supersedes all eight two-fiber histogram cases, using Adrian Dumitrescu and Sumanta Guha's bichromatic diameter theorem and the ordinary diameter bound. Do not repeat those cases. This independent proof uses different hypotheses: two lower doubling orbits with opposite characteristic-three residues and one higher orbit, rank-two anisotropic F3 quotient. It does not use a large diameter matching family classification.

**Theorem (ordinary mathematics, conditional on the earlier exact valuation reduction).** For a real planar configuration of at least five distinct sites with exactly three squared-distance doubling orbits at two valuation grades, suppose both lower orbits have opposite normalized residues in characteristic three and the higher orbit is a singleton valuation palette. Assume the nondegenerate reduced F3 Gram quotient has rank two and is anisotropic. Then the configuration has two rare distances.

The earlier reduction shows there are at most nine occupied residue points. The higher orbit occurs precisely within individual fibers, each containing at most three physical sites by the one-orbit four-point obstruction. Every higher distance has multiplicity at most the sum of the internal edges, at most n. Therefore it suffices to treat the case when the higher orbit consists of exactly one physical distance, the physical diameter L; otherwise the diameter and some distinct higher distance already suffice. Each two-site fiber is a diameter segment, each three-site fiber an equilateral diameter triangle. In what follows, cross lengths between any two fixed different fibers occupy a single physical length orbit, since their nonzero residue specifies which of the two lower squared-distance orbits is involved. The ordinary disjoint-diameter crossing proof in the earlier packet applies: four endpoints of two disjoint diameters form a convex quadrilateral with those diameters as crossing diagonals.

## 1. An equilateral diameter triangle

Any external site has three distances to its vertices in one length orbit. Choose the largest orbit member M strictly below L. Every one of the three distances is at most M, and at most one can be smaller: two smaller ones are at most M/2 and would sum to at most M<L, contradicting the diameter side of the equilateral triangle. Hence at least two distances are exactly M. For a fixed pair of vertices, the circle intersections have heights ±z above their side, where z^2=M^2-L^2/4, while the third vertex has height H=√3 L/2. The negative intersection cannot be within M of that third vertex, since (H+z)^2≥H^2+z^2=M^2+L^2/2>M^2. There is at most one admissible point per vertex pair, hence at most three external sites per lower orbit and at most six total. Thus n≤9.

## 2. Two diameter segments with one cross orbit

Let the four endpoints be in convex cyclic order. Write M for the maximum of the four cross-side lengths. All sides not equal to M are at most M/2. No two adjacent sides can both be smaller, as their two-edge path joins endpoints of a diagonal of length L>M. Therefore there is a pair of opposite sides of length M. Equal diagonals and opposite equal sides force the other pair to be parallel: write the two diagonals' endpoints as ±u and w±v, with |u|=|v|=L/2. Equality of opposite sides gives w·(v-u)=0, after choosing signs. As (v+u)·(v-u)=0 and the two crossing directions are nonparallel, w is parallel to v+u. The other two sides, with vectors w±(v+u), are parallel. The quadrilateral is an isosceles trapezoid, allowing a rectangle. Its bases x,y>0 are M times integer nonpositive powers of two. Choose horizontal coordinates (-x/2,0),(x/2,0),(y/2,h),(-y/2,h), with h>0. Then
    M^2 = h^2+(x-y)^2/4,
    L^2 = h^2+(x+y)^2/4 = M^2+xy.
Write x/M=2^(-a), y/M=2^(-b), a,b nonnegative integers, k=a+b. Thus L^2/M^2=1+2^(-k). At the characteristic-three valuation, M^2 is in the lower grade and L^2 is strictly higher, so the rational ratio reduces to zero; since 2=-1 in the residue, k is odd. In particular a≠b.

The normalized dot product c between the two physical diameter unit directions, up to sign, is
    c = (2M^2-x^2-y^2)/(2L^2).
It is a nonzero rational number. Its rational dyadic valuation is
    v_2(c) = k-2 max(a,b)-1 = -(|a-b|+1),
a strictly negative even integer: in the numerator the term with the larger exponent has uniquely smallest dyadic valuation; the denominator has valuation 1-k after normalizing by M^2. No assumption of a dyadic place in the original metric field is needed; these particular dot products are rational.

## 3. Three doubled fibers impossible

For any three doubled fibers, choose oriented unit vectors along their diameters. Let c12,c13,c23 denote their dot products. Each is rational with valuation -m,-n,-p respectively, where m,n,p are positive even integers, by the preceding pair calculation (the cross orbit may vary from pair to pair). The planar rank-two Gram identity is
    1+2 c12 c13 c23-c12^2-c13^2-c23^2=0.
The valuations of the five terms are 0, 1-m-n-p, -2m, -2n, -2p. Sort m≥n≥p. If m=n, the product term has strictly smallest valuation because p≥2. If m>n, the smallest square valuation -2m is unique among squares; the product valuation is odd, so cannot equal it. Thus in every case the full sum has a unique smallest valuation, impossible in Q. Consequently at most two fibers can be doubled. In absence of triangle fibers, n≤9+2=11. If n≥11, necessarily n=11, every F3 quotient point is occupied, and exactly two fibers are doubled.

## 4. Excluding the full nine-residue, two-double case

Let the two doubled residue points be U,V. The third point P on their affine F3 line has the same nonzero norm to U and V as their mutual norm, since nonzero scalars in F3 square to one. It is occupied and singleton. The four distances from physical P to the diameter endpoints belong to the same orbit as the four trapezoid sides. Normalize M=1. Since L^2=1+2^(-k) with k odd, L<2, so every cross distance from P is at most 1. Each is either 1 or at most 1/2. Each diameter pair contains a unit distance, since L>1.

There are at most two small distances. Exactly one small distance is impossible: one base has both distances equal to 1, forcing P onto the perpendicular symmetry axis, hence equal distances to the other base as well. Four unit distances are also impossible. With P=(0,t) and all four unit, |t| and |t-h| are each at least √3/2 because x,y≤1, while √3/2≤h≤1. If 0≤t≤h their sum is at least √3>h; outside that interval the larger absolute value is at least h+√3/2≥√3>1, inconsistent with unit distances.

Two small distances cannot be on a diameter. If on a leg, triangle inequality along that unit leg forces both to be 1/2 and P its midpoint. The other two distances must be 1 by the two diameter constraints. Apollonius gives their squares as (x^2+L^2)/2-1/4 and (y^2+L^2)/2-1/4, forcing x=y, contrary to odd k.

Thus both small distances are on one base, say the base x, and both distances to the other base are 1. By symmetry P=(0,t). We have |t|≤1/2, h≥√3/2 and t=h-√(1-y^2/4). Hence
    |t|=x|2y-x|/[4(h+√(1-y^2/4))] < x/2.
The common small distance to base x is between x/2 and x, strictly below x. As both that distance and x are powers of two, it equals x/2. Consequently t=0 and x=2y: P is the midpoint of the larger base. Relabeling bases covers the other case.

The anisotropic binary form over F3 is a scalar multiple of x_1^2+x_2^2 after a change of basis (diagonalize and use the two possible nonzero coefficients; opposite coefficients would be split). Translate the residue of P to 0, so U=a, V=-a. Let b=(-a_2,a_1) in these coordinates. Then Q(b)=Q(a)≠0, and Q(b±a)=2Q(a)=-Q(a). There is an occupied singleton X with residue b. Thus XP belongs to the original orbit M, while all four distances from X to the diameter endpoints are in the other orbit. In the physical coordinates above let X=(s,t). The difference of its squared distances to the endpoints of the larger base x=2y is twice the analogous signed difference for the smaller base y. Every nonzero difference of two numbers from one squared-distance doubling orbit has, after dividing by any fixed representative of that orbit, an even dyadic valuation: 4^i-4^j has valuation 2 min(i,j). A ratio of two such differences cannot be 2. Therefore both differences vanish and X lies on the symmetry axis, so s=0.

Now t≠0 since X differs from P, and |t| is a power of two in units M=1. Its squared distances to the larger and smaller base endpoints respectively are
    A=t^2+y^2, B=t^2+1-2th,
where h=√(1-y^2/4). The number h is irrational: y=2^(-b) with b≥0, so h^2=(4^(b+1)-1)/4^(b+1), whose integer numerator is strictly between (2^(b+1)-1)^2 and (2^(b+1))^2. Thus A is rational positive, B irrational, yet B/A must be an integral power of four from the other cross orbit. Contradiction.

This excludes n=11 and proves n≤10 in the last diameter-only case. The previously verified 5..10 result finishes. Combined with the split/rank-one opposite-lower cases in the earlier packet and the nonopposite lower-palette result, this closes the remaining opposite-lower two-grade three-orbit profile in ordinary mathematics. It does not complete other three-orbit profiles or the unrestricted root.

## Verification scope

The new Lean module contains polynomial Gram/trapezoid identities, a sorted valuation minimum arithmetic lemma, residue orthogonal norm identity and cardinality endpoint. No native grade is claimed before the actual runner succeeds; the geometric construction, rational dyadic valuation transfer, midpoint rigidity and full finite-configuration proof remain ordinary. The exact replay checks arbitrary bounded integer representatives only as corroboration; the arguments above are not inferred from enumeration.
