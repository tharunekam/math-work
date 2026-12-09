# Elliptic arithmetic for the four ratios at interval length six

Let X=(2n+7)², Y=(2m+7)², G(T)=(T−1)(T−9)(T−25). This packet concerns G(Y)=rG(X) with 49≤X<Y and r=b/a in {2,5/2,5,10}. Although X,Y are odd squares in the interval problem, the height and logarithm bounds below apply to arbitrary integers in this range. The signed harmonic integral, the arithmetic of the pole, and a full elliptic group basis specify the inputs for an effective bound on X. Converting an initial bound to a complete classification requires the separate real-period and lattice calculations.

## Signed curve and map

Write s=X−1, w=Y−1 and l=w/s. Dividing the cubic equality by s gives

    F=(l³−r)s²−32(l²−r)s+192(l−r)=0.
    h=((l³−r)s−16(l²−r))/8 = 2(l²−r)−24(l−r)/s.
    h²=D(l)=l⁴+3r l³−8r l²+3r l+r².

Take O=(0,r) as origin on the double cover and B=(0,−r) as opposite point. The integral Weierstrass model E, with coordinates (U,V)=(a²x,a³y), is

    V²=U³−8ab U²+5a²b² U+a²b²(9b²+32ab+9a²),
    x=(2r(h+r)+3rl)/l²,
    y=((x²−4r²)l−3rx−6r³)/(2r).

The generic inverse is l=(2ry+3rx+6r³)/(x²−4r²), h=(xl²−3rl)/(2r)−r. The pole at O maps to the Weierstrass origin. At B use the regular limit x_B=9/4+8r, y_B=−3x_B/2−3r². The maps agree on dense open sets, hence extend to the smooth complete genus-one models. The positivity branch always has l>1 and the displayed forward formula applies. Smoothness follows directly by reducing the integral Weierstrass cubic at any one of the good primes in trace.json. For the quartic, D(0)=r² and birationality to this nonsingular cubic force the squarefree smooth genus-one double cover.

Put α=r^(1/3)>0. The real exterior branch follows the unique Y>X solving G(Y)=rG(X) on X≥49, since G is increasing there. As X grows, l→α and h→2(α²−r). Its signed endpoint Pα has U=4ab−2bβ+3β², where β=aα is an algebraic integer with β³=a²b and |β|<3 at every embedding. The invariant differential is

    dU/(2V)=−dl/(2ah)=8 dX/(a G′(Y)).

Indeed F_s=16h and F_l=G′(Y). With the signed path v=∫_(Pα)^P dU/(2V), for every X≥100 it follows that

    −4/(aX)≤v<0,

because G′(Y)=3Y²−70Y+259>2Y² on Y≥100 and Y>X. Thus v is nonzero. In the omitted interval 49≤X<100 exact enumeration of all X<Y<4X finds only (X,Y,r)=(64,100,5); both coordinates are even squares, so it cannot represent consecutive-product centers of length six. The upper cutoff 4X follows from w<4s proved below. The model transformations, differential equality, norm, and pole formula are checked symbolically in maps.py.

## Full group and nonperiodicity

The official Magma V2.30-1 computation in mw-direct-trace.m and mw-direct-trace.txt reports the full Mordell–Weil group Z³ with both proof flags true, for every one of the four models. The first flag certifies the rank, the second the full group. The signed basis points are in the reported order.

| r | G₁ | G₂ | G₃ | Coordinates of Tr Pα | Good p, #E(F_p) | [#E(F_p)/3]Tr |
|---|---|---|---|---|---|---|
| 2 | (10,6) | (1,−21) | (4,18) | (−2,1,1) | 11, 15 | (3,7) |
| 5/2 | (50,90) | (1010,30810) | (266,−3654) | (−9,−3,2) | 17, 24 | (11,1) |
| 5 | (9,92) | (21,64) | (−5,−90) | (−2,5,−6) | 19, 21 | (15,18) |
| 10 | (−10,−330) | (41,279) | (70,−330) | (−2,3,2) | 13, 18 | (1,4) |

The quartic involution acts as P↦B−P, since each fiber of l is linearly equivalent to O+B. The function h−2(l²−r) has four distinct simple zeros at the three conjugate poles Pα and P_r=(r,2(r²−r)), by D−4(l²−r)²=−3(l−r)(l³−r). Its order at each of the two infinities is −2 since h/l²→±1. The cubic l³−r is irreducible by the rational-root criterion. Consequently Tr Pα=2B−P_r. Independently adding and multiplying points over Q gives exactly the coordinate vectors in the table. Finite-field point counting and chord arithmetic prove Tr Pα∉3E(Q), independently of those vectors. If Pα−Q were torsion for any rational Q, its trace would be rational torsion, hence zero, contradicting this calculation.

The separate fully split prime tests in trace.json remove even the dependence of this nontorsion result on the Magma torsion output. At four good primes p>3 per ratio splitting l³−r completely, the finite groups have orders with greatest common divisor one. The completion of the splitting field there equals Q_p, so for good reduction its whole torsion injects at p>2, as the formal logarithm is injective on the formal group over pZ_p. Alternatively, the displayed orders at all four primes other than any prime divisor of a putative torsion order suffice for prime-to-residue-characteristic injectivity, as one checks directly. The difference of two signed conjugates of Pα has nonzero reduction. It cannot be torsion. Every pair of conjugates is in the same unordered Galois orbit, and torsion of Pα−Q would force torsion of all conjugate differences.

[Magma Handbook, full Mordell–Weil group flags](https://docs.magma-maths.org/v2.30-1/ArithmeticGeometry/EllipticCurvesOverQAndNumberFields/mordell-weil.html)

## Exact height bounds

Use the polarization 2O, with h_x=h(U:1) and canonical height hhat=lim 4^(−j)h_x(2^jP). This height is twice the conventional degree-one normalization. The surface arguments for the earlier five-term problem are unnecessary here.

For an integral Weierstrass model V²=U³+uU²+vU+w, put b₄=2v, b₆=4w, b₈=4uw−v². The duplication polynomials, homogenized to degree four in (U,Z), are f(U,1)=U⁴−b₄U²−2b₆U−b₈ and g(U,1)=4U³+4uU²+2b₄U+b₆. Their maximal coefficient one-norm C gives hhat−h_x≤log(C)/3 over every number field. In the reverse direction the exact Sylvester matrix for degree-three multiples of f,g gives integral identities for N U⁷ and N Z⁷, using the same nonzero determinant N. For primitive integral coordinates (U,Z) let H=max(|U|,|Z|). Then gcd(f(U,Z),g(U,Z)) divides N. If B is the larger sum of the absolute coefficients of the two multipliers for either identity, the triangle inequality gives |N|H⁷≤BH³ max(|f|,|g|). After removing the gcd this yields h_x(2P)≥4h_x(P)−log B. Telescoping gives h_x−hhat≤log(B)/3 at every rational point.

At a positive integer solution s=X−1≥48 and w=Y−1>s. The equality w(w−8)(w−24)=r s(s−8)(s−24) implies w³/4<r s³ and w<4s. Substitution in the projective U-coordinate gives

    (4ab w²−2b² s²−48ab w+48b²s+3ab ws : w²).

Its height is at most 2log X+log1200 since the numerator has absolute value ≤(80ab+3b²)s² and the denominator <16s². The pole is integral in its cubic field with |U(Pα)|≤4ab+6b+27 at every archimedean place, directly giving the stated bound for hhat(2Pα). The Gram computation obtains the primitive bit lengths at the sixth duplication of each G_i and G_i+G_j. The reciprocal discrepancy and the forward discrepancy enclose the six canonical heights by an interval of radius O(1/4096). Exact polarization and the maximal error row sum enclose the least eigenvalue from below via Sylvester's positive-definiteness criterion.

| r | upper hhat−h_x | upper h_x−hhat on E(Q) | λ_min strictly above | hhat(2G_i) below | hhat(2Pα) below |
|---|---:|---:|---:|---:|---:|
| 2 | 4 | 15 | 1/4 | 8 | 32 |
| 5/2 | 6 | 24 | 1/32 | 17 | 44 |
| 5 | 5 | 21 | 1/16 | 10 | 40 |
| 10 | 6 | 25 | 1/8 | 12 | 44 |

In particular, writing P=Σn_iG_i gives ||n||₂²<32(2log X+log1200+6). All upper/lower duplication constants, bit bounds, eigenvalue tests, and trace coordinates are computed exactly in heights.py, using rational bounds for log 2 and finite Taylor lower bounds for exponentials.

For the stable Faltings height, all three roots e_i of the integral Weierstrass cubic have |e_i|<200 at every archimedean place, by the triangle inequality 80/200+500/200²+122900/200³<1. The fourth powers of the three nonzero even theta constants are proportional, up to signs and permutation, to the three differences e_i−e_j. The translation from the Weierstrass cubic to the depressed model preserves differences. The fourth odd theta constant is zero. These differences are algebraic integers, of modulus below 400 at every embedding, hence the Euclidean projective theta height at level two satisfies 0≤hΘ≤(1/4)log400+log2<3. Pazuki's Corollary 1.3(1) with (g,r)=(1,2) gives |hΘ−hF/2|≤24log(4)log(max(hΘ,1)+2), hence |hF|<200 in the normalization of Gaudron.

[DLMF §23.6(i), theta constants and half-period values](https://dlmf.nist.gov/23.6) · [Pazuki, Theta height and Faltings height, Corollary 1.3](https://www.numdam.org/item/BSMF_2012__140_1_19_0.pdf)

## Application of the logarithm theorem

Use the product E⁵ with the doubled logs of the three basis generators, the doubled signed pole, and one primitive real period. With β=(n₁,n₂,n₃,−1,m), the coefficient morphism E⁵→E admits an integral splitting and sends the exponential of the five fixed inputs to 2(P−Pα). Absolute simplicity is automatic for an elliptic curve. No multiple of this image vanishes, by the pole trace computation. Thus for any proper algebraic subgroup containing a multiple of the fixed exponential, its tangent space maps surjectively to the target elliptic line. This proves Gaudron's transversality condition (1) with graph codimension t=1; the proper subgroup cutting out the period coordinate precludes the stronger density condition. Use y=1, n=g=5, D=3 and c₈=60^468 from (14) with the ordinary option T=1. The quotient Arakelov height for L=2O is −hF+(1/2)log(π/2)+log||β||₂ by the split primitive coefficient map and the Gaudron quotient metric. In particular the arithmetic hypotheses are unconditional and the coefficient lengths are explicitly bounded. Numerical analytic inputs and lattice reductions are separate deliverables.

[Gaudron, Formes linéaires de logarithmes effectives sur les variétés abéliennes, Theorem 3.1](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

## Replay

Run python replay.py using Python 3 and SymPy. The three exact stages verify their frozen output. The Magma transcript is the authoritative full rank and group-index input. The separate inverse-map diagnostic only records an unsupported inverse operation in the preliminary program. The direct-trace run completed all four curves.
