# Sparse one-dimensional progressions in the plane: pinned and two-color bounds

Erdős 661 / w32. Ordinary proof, not Lean-verified. The two color sets need not belong to any common lattice. The steps, directions and translations of the progressions may all depend on the instance.

Let A consist of n distinct planar points supported on r **distinct** lines. On each line the selected points lie in an arithmetic progression of at most T indices (holes arbitrary), with an arbitrary nonzero real step vector. Each point on multiple lines is assigned to just one. Fix a real pin b. Write h(b) for the maximum number of these support lines at a common unsigned perpendicular distance from b. There is an absolute function L(T)=exp(O(log(2T)/loglog(3T))) such that the number of ordered pairs at equal distances from b satisfies

    E_b ≤ 2 h(b) n + r² L(T).
    |{dist(a,b):a∈A}| ≥ n²/[2 h(b) n + r² L(T)].

In particular **parallel** progressions of arbitrary individual step lengths and origins satisfy h(b)≤2, simultaneously for all pins, with no condition on the spacings between lines. If T is polynomial in n and r≤n^(1/2−ε), every pin gives Ω(n) distances. Nothing requires A to be dense in its progressions.

## Equal-radius pairs in two progressions

On one line the squared radius at its index i is (u i+s)²+d², where u≠0 is its signed Euclidean step, s gives the foot of the perpendicular relative to the progression, and d≥0 is the line's distance from the pin. For a second line use (v j+t)²+e². If d=e, each fixed source point has at most two matching points on this target line. Summing over all such rows costs at most 2h(b)n ordered pairs.

If d≠e, the curve in the two integer index coordinates (i,j) is a nonsingular hyperbola, affinely equivalent to X Y=1. If it contains at most four index pairs there is nothing to prove. Otherwise its conic equation is determined up to scale by five integer solutions. For uniqueness, restricting any quadratic to (X,Y)=(z,1/z) and multiplying by z² gives a polynomial of degree at most four. Five distinct parameters force it to vanish identically; the only such degree-two equations are multiples of XY−1. The original index coordinates lie in {0,…,T−1} independently, so signed evaluation minors give integer coefficients of absolute size O(T⁸) with absolute constants. The xy term vanishes in these index coordinates. After sign normalization the equation is

    A i² − B j² + C i + D j + E = 0,   A,B>0.

It follows that

    X² − AB Y² = N,
    X=B(2Ai+C),   Y=2Bj−D,   N=B(BC²−AD²−4ABE).

Here N≠0 since the original hyperbola is nondegenerate. The integer N and both quantities |X±√(AB)Y| are bounded by T to an absolute power (allow a multiplicative constant for small T). If AB is a square, factor the left side in Z to get O(τ(|N|)) possibilities. If AB is not a square, each index pair determines an algebraic integer x=X+√(AB)Y of norm N in a real quadratic field, and this map is injective. Unique ideal factorization bounds the number of possible ideals (x) by τ(|N|), independently of the field. In each such principal ideal, the quotient of any two possible generators is a unit. Their physical absolute values range from at least |N|/T^C to at most T^C. Any real quadratic unit with absolute value >1 in the chosen embedding has absolute value ≥(1+√5)/2: its two conjugates have product ±1, its trace is an integer and after changing sign one can assume it is positive at the chosen embedding. Thus distinct absolute unit values are geometrically spaced and there are only O(log(2T)) possible generators, accounting for signs. The elementary divisor bound absorbs this factor into L(T). With at most r² ordered line pairs of this nonmirror type the asserted energy estimate follows, and Cauchy–Schwarz bounds the pinned palette.

## A pin among an arbitrary second color

For any three distinct lines there are at most four points at equal unsigned distances from all three. Indeed the equal-distance locus for the first two is their at most two angle bisectors (one midline for parallel lines); intersect those for the first and third. No whole bisector can coincide in the two pairs: reflection in it would send the first line to both distinct target lines. This reasoning includes parallel or concurrent triples and distance zero. Thus, for any finite second color B of m>0 distinct planar points,

    Σ_{b∈B} choose(h(b),3) ≤ 4 choose(r,3).

Some pin has h(b) ≤ 2 + O(r/m^(1/3)). Substituting into the energy bound gives an actual cross-palette lower bound with arbitrary opposite color. For m=n, T≤n^C and r≤n^(1/3), at least one pin sees Ω(n) distances, without any restriction on the support-line directions or on how the second color was constructed. The analogous bound from the displayed formula is useful for intermediate r as well. For example when r≤n^(1/2−ε) the r²L(T) term is o(n), but the possible h(b) loss remains if there are many nonparallel support lines.

A stronger result follows by weighting the same triple count by each individual source line. For fixed ℓ, let h(b,ℓ) count the lines at the same unsigned distance from b as ℓ, including ℓ. Then

    Σ_{b∈B} choose(h(b,ℓ)−1,2) ≤ 4 choose(r−1,2).

Indeed every contribution specifies two other lines and a center equidistant from all three. As h≤2+sqrt(2 choose(h−1,2)) for integers h≥1, Cauchy–Schwarz gives mean_b h(b,ℓ) ≤ 2+2r/√m. If n_ℓ points were assigned to ℓ, the exceptional part of E_b is at most 2 Σ_ℓ n_ℓ h(b,ℓ). The nonmirror part remains ≤r² L(T) at every pin. Hence at least one b∈B satisfies

    E_b ≤ (4+4r/√m)n + r² L(T),
    |{dist(a,b):a∈A}| ≥ n² / [(4+4r/√m)n + r² L(T)].

In particular for m=n, T≤n^C, and any r≤n^(1/2−ε), there is a pin with Ω(n) distinct distances. The rows may point in completely different directions and have unrelated real origins and step sizes, and B is completely arbitrary. More generally r²L(T)=O(n) and r=O(√m) suffice, without fixing an exponent gap.

No universal statement about all finite planar sets or about arbitrary real point spacings along a line is asserted. Concentration on few independently stretched or offset arithmetic rows cannot supply a balanced little-o example in the stated regimes, even if there is no common planar mesh.
