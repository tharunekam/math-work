# Pell pairs on adjacent full-split Edwards quotients

Let εʲ=Tⱼ+Uⱼ√D be powers of a positive norm-one Pell unit and put u=Tₘ,v=Tₙ with m>n≥1. Their Edwards parameter d=(u²+v²−1)/(u²v²) has 1−d=e² with e=D Uₘ Uₙ/(uv). On ordered roots 0,d,1, quotient by (1,0) has abscissa z(z−d)/(z−1) and new roots 0,(1−e)²,(1+e)². At the source z=1/u² the image is 1/(u²v²). The normalized new parameter is d′=[(1−e)/(1+e)]²=(Tₘ₋ₙ/Tₘ₊ₙ)², with index Tₘ₊ₙ and rational partner Uₘ₊ₙ/Uₘ₋ₙ. This follows by substituting into (k²−1)/(d′k²−1).

## Integral marks on both vertices

Set u≥2 and v=2u²−1, corresponding to the first and second powers of u+√(u²−1). Then d=(4u²−3)/(2u²−1)², d′=1/(4u²−3)², and the new integral pair is (4u³−3u,4u²−1). The first vertex has a positive chart at a=2u²−2, b=2u²−1, c=4u²−3 and x=1, with square root 2ub. On the second vertex 1/d′ is integral, so no integral pair can meet the [necessary unit-interval condition](../SharpIntegralMarks.md). If t²−2u²=−1, the first curve has the additional diagonal pair (t,t). Its image is the branch point at (1−e)² on the second curve. This applies to all four complementary-square cases of the [integral pair census](../../integral-edwards-collisions/SplitIsogenyFamilies.md).

For this natural target chart on the first vertex, the only polynomial inputs over Q[u] are 0 and 1. On Y²=(X+bc)(X+ac)(X+ab), write M=abc and x=X/M. The root differences have absolute factors c,b²,a². The geometric fibres are I₂ at the two roots of c and I₄ at the four roots of a,b and at infinity. Indeed dividing X by u⁴ at infinity shows two roots colliding to depth two. The fundamental line bundle has degree two and the surface is K3. The Picard rank bound 20 gives geometric Mordell–Weil rank at most 20−2−2−5·3=1.

The section H=(0,M) doubles to (−ab,0). There is no odd-order torsion by the height formula and the two-power component groups. The left and middle branches cannot be halved due to the simple factor c. For H and its translates by E[2], the first Kummer coordinate modulo geometric squares is either bc or b, depending on the translation. Neither is square. Hence there is no eight-torsion. Geometric torsion is Z/2 × Z/4.

The section P=(M,2ubM) at x=1 meets O once at infinity. At the two I₂ fibres it contributes 1/2 each. At each b=0 the two differences X(P)+bc=b²c and X(P)+ab=2ab² have order two, giving the central I₄ component with contribution one. At a=0 both X(P)+ac=ac(b+1) and X(P)+ab have order one, giving 3/4 each. Its Shioda norm is 4+2−1−2−3/2=3/2. The height denominators divide four, so the index squared divides six. The section is the full geometric generator. All these generators are rational. At infinity P has formal order one, while a nonzero torsion section cannot lie in the characteristic-zero formal group. Polynomial X excludes finite intersections with O. For nP plus torsion the norm is consequently 3n²/2≤6. Checking n=0,1,2 and all eight torsion elements yields only x=0 and x=1.

## The negative-Pell base change

There are no new rational sections after extending to the function field of t²=2u²−1. Parametrize by the slope z through (u,t)=(1,1), writing

    F=z²−2, V=z²−4z+2, u=(z²−2z+2)/F, t=−V/F,
    A=−8z(z−1)(z−2), B=V², C=2V²−F².

Then (a,b,c)=(A,B,C)/F². The polynomial roots −BC,−AC,−AB have differences F²C,B²,A². The nonconstant irreducible bad factors are F,V,C,z,z−1,z−2. A zero of C generates a field containing Q(√2,√3), since at that point u²=3/4 and t²=1/2. Thus the degree-four C is irreducible. The only possible constant bad prime is 2. At z=24 the six values 574,482,135172,24,23,22 have respective private odd primes 7,241,47,3,23,11 with odd valuation. The [split Kummer specialization proof](../quartic-base-change/TwoPolynomialInputs.md) applies. At the specialized roots 0,44535929872,53974440976 full two-descent gives rank at most one. P gives equality.

The two I₄ fibres b=0 ramify to I₈, all others are unramified. The norm of P doubles to three. Since eight times the height pairing is integral, the squared index divides 24. Write δ for the first two split Kummer coordinates. Here b=t², so δ(P)=(c,2ac), δ(H)=(c,ac), and E[2] has images (1,1) and (c,−c). Every torsion translate of P has a nonsquare class among c, −2a, or the constant 2. This excludes halving. H and its E[2] translates likewise leave either c or the nonsquare −a, so no eight-torsion appears. The simple zeros of c exclude a second independent four-torsion class. Odd-order torsion is again impossible. Thus the entire rational group descends to Q(u). The affine coordinate ring Q[u,t]/(t²−2u²+1) meets Q(u) in Q[u], so even on this conic the only polynomial target abscissas remain 0 and 1.

## Square d and rational companion marks

For d=e² with h²=u²+v²−1 and e=h/(uv), quotient instead by (0,0). Its abscissa map is (z−d)(z−1)/z. Translate the new smallest root and divide by (1+e)². The companion parameter is d′=4e/(1+e)². The two Edwards coordinates of the transported point are (uh+v)/(2√(huv)) and (vh+u)/(2√(huv)). Indeed (uv+h)²+(u²−1)²=(uh+v)², and the Edwards relation gives the partner. Equivalently the coordinates are (1+eu²)/(2u√e) and (1+ev²)/(2v√e). They are rational exactly when d is a rational fourth power.

Every integral Edwards pair already gives zero direct positive inputs on the original vertex for every square d. Indeed order 2≤u≤v and put h²=u²+v²−1. Then h is an integer strictly exceeding v, so u²−1=(h−v)(h+v)≥2v+1. Also h²<2v² gives 1/d=(uv/h)²>u²/2>v. The sharp destination bound excludes both coordinates independently of all origins and torsion choices.

The companion vertex also excludes every one of these integral pairs, with no height cutoff. In fact the argument only needs rational source coordinates and e=√d rational. Its quotient abscissa X before the final rescaling has X=[(uh+v)/(uv)]² and X−4e=[(uh−v)/(uv)]². The other identity-component abscissa arises by interchanging u and v. Their ratio in any positive target chart is b(1+ax)/[a(1+bx)], a rational square. Thus b(1+ax)=m S², a(1+bx)=m T² for one positive squarefree integer m and integers S>T. Their difference b−a=m(S−T)(S+T)>2√(abx). Now (b−a)/b<d′=c(b−a)/[b(c−a)], so

    x < (b−a)²/(4ab) < d′²/[4(1−d′)] = 4d/(1−d)².

This excludes every positive integer x if d≤3−2√2. For integral pairs with d square there is no solution with u=2 or 3: the bound v≤(u²−2)/2 already excludes u=2, and u=v=3 would require h²=17. Hence u≥4 and d<2/u²≤1/8. Both vertices exclude all direct marks uniformly.

None of the eleven square parameters of the [census](../../integral-edwards-collisions/SplitIsogenyFamilies.md) is a fourth power. The quotient elliptic abscissas are still rational. Among 44 identity-component abscissas from their 22 pairs, four exceed q²/p on the normalized integral model. Their source parameters are 4489/80586529, 1024/4190209, 1181569/5584416480769 and 44521/226076475625. Exhaustion over rational origins leaves zero integral chart candidates.

On the census gap-three family d=r²/(2r²−1)² with h₀²−32r²=−7, a fourth power requires coprime r=m² and 2m⁴−1=n². Ljunggren’s theorem gives m=1 or 13. The first is degenerate, and r=169 forces h₀²≡10 modulo 11. This proves the obstruction across the whole family. [Tzanakis, Simplifying the solution of Ljunggren’s equation](https://www.math.uoc.gr/~tzanakis/Papers/LjunggrenEq.pdf)

Dropping the gap-three condition leaves exactly one nondegenerate fourth power in the larger one-pair family. It is r=169, with pair (338,57121) and d=(13/239)⁴. On the companion at 9653449/820536025 the rational coordinates are 19364357/2100332 and 4826725/3107. Its only destination above the bound is 23297274225625, which has zero integral origins. Both coordinates on the source are ≤1/d. On the third vertex, 89000015/252047376, only 18780869663231938600464/3224536225 exceeds the bound, again with zero integral origins. The middle vertex passes both endpoint square tests; each outer vertex passes only the test leading back to the middle. The middle-root product on any real split vertex is negative.

For the finite origin calculation write Z=n/d₀ in lowest terms and H=h/k>q for the primitive origin. The target step is L=lcm(h,h−pk,h−qk). Since kZ−h is a positive multiple of L, d₀ divides k. Writing k=j d₀ gives h|n, (h−pk)|(n−p d₀), and (h−qk)|(n−q d₀), since j is coprime to all three divisors. The verifier enumerates every pair of the first two divisors, recovers k and the third divisor, and checks positivity and divisibility. No candidate requires a final twist check. Run `python verify-transports.py`, `python ../quartic-base-change/verify-sections.py` and `node ../quartic-base-change/verify.mjs`.
