# Mixed Pell two-mark family: effective degree and squareclass reduction

Consider z,W>0 with W²−27z²=1 and z an odd integer. Let t=z², a=(t−1)/4, b=t and c=(9t−1)/4. Write F(x)=(1+ax)(1+bx)(1+cx). This note reduces classification of any fixed rational formula x∈Q(z,W) giving positive integer square marks at infinitely many such parameters to two explicit polynomial identities for each even pole order 2≤d≤34. The known values x=3 and x=36t−12 are examples. The remaining finite rank calculations belong to the companion scout packet.

## Regularity and absence of finite ramification

Let K=Q(√3) and η=W+3√3 z. Its conjugate at rational parameter values is W−3√3 z=η⁻¹. Thus K[z,W]=K[η,η⁻¹] on the affine conic. Write x=N(η)/(ηʲD(η)) with N,D coprime, D(0)≠0, and coefficients scaled to algebraic integers. A Bézout relation gives PN+QD=C with polynomial P,Q over O_K and fixed nonzero C∈O_K. At an integral parameter η is an algebraic integer and a unit. If x is an integer then D(η) divides N(η), so D(η) divides C in O_K. As the infinitely many positive parameter pairs grow, η tends to infinity and its conjugate to zero. For nonconstant D the absolute norm of D(η) therefore grows unboundedly since D^σ(0)≠0, contradicting division of C. Hence x is Laurent regular and descends to Q[z,W] by conjugating and averaging the coefficients of an expression in z,W.

The smooth projective conic has two geometric points at infinity, conjugate over Q. If F(x) is square in Qbar(z,W), it has even valuation everywhere. Otherwise normalize the conic in the geometrically connected quadratic extension given by y²=F(x). Infinitely many positive integral square values give rational points on the affine normalization outside finitely many exceptional fibers. Enlarge a fixed finite prime set S so the algebra generators of the finite normalization over the affine base satisfy monic equations with S-integral coefficients. Each rational lift over an integral (z,W) then has S-integral values of those generators. By Siegel's theorem on integral points, infinitely many such lifts on this cover, which omits points over both base infinities, require genus zero and exactly two omitted geometric points. Both base infinities must ramify, and Riemann–Hurwitz then allows no other ramification. Thus in either case F(x) has even valuation at every finite place. A constant nonsquare twist in Q(z,W) has no nonzero rational square specializations unless its constant class is a square.

## Two-place unit height bound

Work over algebraically closed constants in characteristic zero. For a nonconstant regular x, its only poles are the two conjugate base infinities, with equal positive order d. Let T comprise all geometric points above t in {∞,0,1,1/9,−1/3,1/5}. The degree-four map to t ramifies only above 0,−1/27,∞. It has two geometric points over 0 and infinity and four over each of the other four displayed finite values, so |T|=20.

Put h_i=x+1/a_i, where (a_1,a_2,a_3)=(a,b,c). Off T, each h_i is integral. Every difference h_i−h_j is a unit, since the only possible finite zeros come from a_i=a_j and their poles come from the zeros of a_i a_j. Thus at most one h_i vanishes there. Their product is F(x)/(abc) and has even valuation, so each h_i has even valuation off T. The multiquadratic function field L obtained by adjoining all S_i=√h_i is therefore unramified outside T. Write D=[L:Qbar(z,W)], let S be all places above T, and let g_L denote its genus. For signs ε,δ∈{−1,1}, set

    w_(ε,δ)=(S_1−εS_2)/(S_1−δS_3).

Every signed pair difference is a unit off S: its two conjugate factors have nonnegative valuations there and product h_i−h_j is a unit. Hence w and 1−w=(εS_2−δS_3)/(S_1−δS_3) are units off S. A nonconstant w of degree H has all points over 0,1,∞ in S; the contributions of these three fibers to ramification are at least 3H−|S|. Riemann–Hurwitz yields H≤2g_L−2+|S|. Constant w has height zero. Applying Riemann–Hurwitz instead to the cover defining L and summing each complete geometric fiber over T gives 2g_L−2+|S|=D(|T|−2)=18D. The sum of the four ratio heights is at most 72D.

At either base infinity, t has a pole of order two, and the three reciprocal coefficients have distinct leading terms 4/t,1/t,4/(9t). Thus every h_i−h_j has a zero of order two there. Above an infinity with ramification index e, every S_i has pole order ed/2. For each pair S_i±S_j exactly one signed difference has that same pole order; the other has a zero of order 2e+ed/2, since their product is h_i−h_j and the residue characteristic is zero. At this place choose the signs giving a large numerator and a small denominator in one w. It has a pole of order e(d+2). As the sum of ramification indices above either infinity is D, the four heights together are at least 2D(d+2). Therefore d≤34.

## Pole parity and the two masks

Use u=(W+1)/z, h=u²−27. Then z=2u/h and W=(u²+27)/h. The two base infinities are the simple roots of h. Write x=N/hᵈ with N∈Q[u], deg N≤2d and gcd(N,h)=1. The three polynomial numerators, with common even constant factors on the first and third, are

    L1=4h^(d+2)+(4u²−h²)N,
    L2=h^(d+2)+4u²N,
    L3=4h^(d+2)+(36u²−h²)N.

All are coprime to h. Let A=h²+12u² and B=h²−20u². The identities 4L2−L1=AN, 4L2−L3=BN and L3−L1=32u²N, together with gcd(N,L_i)=1 up to constants, account for all possible common zeros away from the two infinities. A and B are distinct irreducible quartics over Q. For A the corresponding t is −1/3 and the two coordinates z,W generate Q(√−3,√−2). For B the corresponding t is 1/5 and the coordinates generate Q(√5,√10). In both cases u recovers z,W by the displayed rational formulas, so a root of the quartic has degree four.

The absence of finite branching means that any finite odd zero of one L_i has to be shared with a second L_j. The monic polynomial L2 has degree 2d+4 and is coprime to N. Hence

    L2=A^α B^β Y2²,   α,β∈{0,1},   Y2 monic.

Here the constant normalizes to 1 by monicity. At u=0 one has A(0)=B(0)=729 and L2(0)=(−27)^(d+2)≠0. Positivity forces d even. Then at each base infinity F(x) has pole order 3(d+2), also even. There are no places of odd valuation. A rational function on P¹ with even divisor is a constant times a square. Infinitely many nonzero rational square values force the constant squareclass itself to be trivial. Thus F(x) is already square in Q(u).

The odd-order parts of the other numerators take the form

    L1=λ1 u^ε A^α Y1²,    L3=λ3 u^ε B^β Y3²,

where the only additional finite common place is u=0. Let ν=√27. Then N(ν), L2(ν) are nonzero and L1(ν)/L2(ν)=1, L3(ν)/L2(ν)=9, with A(ν)=324=18² and B(ν)=−540=−15·6². In either expression the factors that depend only on ν² have the same sign at the two real conjugates ±ν, while ν^ε would reverse sign if ε=1. A nonzero square is positive at both embeddings, so ε=0. In Q×/Q×², the kernel of extension to Q(√3) is {1,3}. Consequently λ1 has class (−15)^β or 3(−15)^β, and λ3 has class 1 or 3. Since d is even and F(x) is an actual rational square, λ1λ3 must be square. This forces β=0 and λ1=λ3 modulo squares. Finally u=9 gives rational z=1/3,W=2, c=0 and nonzero L3=4h^(d+2), a rational square. Hence λ3 and λ1 both have trivial squareclass.

We are left with just

    L1=A^α Y1²,   L2=A^α Y2²,   L3=Y3²,   α∈{0,1},   d=2,4,...,34.

All scalars have been absorbed into Y_i. These are necessary identities for every nonconstant formula giving infinitely many positive integer square marks. The sporadic original six-mark existence problem is outside this reduction.
