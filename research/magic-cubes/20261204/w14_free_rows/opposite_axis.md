# A genus-one exclusion on the trace-three axis

Let the trace-three source have constant rational nonzero gap Δ. On any rational elliptic parameter curve C, a family of rational functions satisfying both prescribed traces 3 and 2 cannot have a specialization with all nine roots finite, positive and distinct unless the entire grid is constant. Either coordinate of the source may be the shared coordinate. The real obstruction below handles the opposite orientation to `fixed_displacement.md`, with the constant gap on the trace-three axis.

Write E for the constant Fermat curve, P for the old point and R,S for the two companions on E. The relation R+S=3P gives

    X=R−P,  Y=S−P,  P=X+Y,  R=2X+Y,  S=X+2Y.

For a nonconstant source, use a generator φ of Hom_Q(C,E) as justified in `fixed_displacement.md`. Write X=[n]φ+B and Y=[l]φ+C₁ with n,l integers and B,C₁ rational points. Here at least one multiplier is nonzero. Let T be the unique finite real flex with shared coordinate zero. It has order three. The shared coordinate is injective on the affine real locus.

## A real collision on the trace-two target

At a parameter with X=O one has R=P and S=2P. We prove that the common P must belong to {O,T} if a completion exists. The same conclusion applies at Y=O by symmetry. If P does not belong to this set, its shared coordinate c is finite nonzero. Normalize by c so the shared coordinates are 1,r,s with r specializing to 1.

The necessary trace-two equation on the other axis is

    F₂=Z³r³s³−3ZK²r²s²+3DZ²Krs+H³(r³+s³)−DK³=0,
    D=1−a³, Z=1+a³, H=a⁴−2a, K=1−2a³,

where a is its normalized old lower coordinate. This is the chord identity at −2P for the target old point of `multiplier_sections.md`. Its leading coefficient in a^12 is r³+s³+6rs−8.

If 2P is finite, s specializes to a finite value different from 1: equality of the shared coordinates would force 2P=P. At r=1 the leading coefficient is (s−1)(s²+s+7)≠0, so a is regular at the parameter and has a real specialized value. The other lower coordinates are finite by the cubic equations. If 1−a³≠0 there, the first new and old target points coincide, since r=1 and real cube roots are unique. The trace-two relation then makes the other target point coincide as well, contradicting s≠1. If a=1, direct substitution gives F₂=(s−1)(7s²+s+1)≠0.

If 2P=O, the shared coordinate s has a pole (an identically infinite companion is already excluded). Divide F₂ by s³. Its coefficients in a are regular near the parameter and its leading coefficient at the parameter is 1, so again a has a finite real value. The residual condition is

    (1+a³)³+(a⁴−2a)³=0.

Thus a⁴+a³−2a+1=0. For a≤1 this polynomial equals (a²+a−1)²+a²(1−a) and is strictly positive: the two nonnegative terms have no common zero. For a>1 its positivity follows from a⁴+a³>2a. This contradiction proves the collision assertion for all possible real points.

## The two maps

If n,l are nonzero, evaluate at all real parameters with X=O. Such parameters exist because φ(C(R)⁰)=E(R). The resulting values P=Y form a coset of the subgroup of E(R) of order |n|/gcd(n,l). This coset lies in {O,T}. A coset of size two would have two elements differing by a point of order two, whereas T has order three. Thus the coset has size one, giving n dividing l. The same argument at Y=O gives l dividing n.

If l=−n, P is constant. At some real parameter X=O, so the constant P is O or T; either choice prevents a finite positive old shared root. If l=n, there is a constant J with Y=X+J. At X=O the old point is J and at Y=O it is −J. The only point with itself and its negative in {O,T} is O. But J=O gives X=Y, so R=S identically.

If n=0 then X is a constant J and Y has nonzero multiplier. At Y=O the collision assertion gives J=O or J=T. The first choice gives R=P identically. The second gives R=P+T: the logarithms of the two real points differ by one third of the period modulo the period. Two positive points of a real Fermat gap belong to the same open arc of length one third and cannot have this difference. Interchanging X,Y deals with l=0.

Finally, for a constant source with three distinct positive shared roots at the putative specialization, the unknown trace-two axis has only finitely many admissible old lower roots. Indeed the leading quartic coefficient is nonzero at this positive triple: trace two implies r+s>2 after normalization, and the coefficient factors as (r+s−2)(r²+s²+4−rs+2r+2s). Hence the third column too must be constant.

## Consequence for moving gaps

Combine this argument with `moving_gap_corollary.md`. For a projectively nonconstant mixed-(2,3) construction over Q(t) with a nine-positive-root rational specialization, the cube class of **each** axis gap must have at least four geometric places of valuation nonzero modulo three. Apply separately to each gap the normalization w³=D(t)/D(t₀), pointed by w=1 at the rational specialization. Genus zero gives only constant maps to the fixed elliptic curve. Genus one is excluded by the present proof for a normalized trace-three gap and by `fixed_displacement.md` for a normalized trace-two gap. This result concerns moving constructions; it permits isolated rational grids and higher-genus normalizations.
