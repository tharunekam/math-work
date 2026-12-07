# Exact rank four and every recurring rational input on a fixed (1,4) Pell pencil

Take an odd positive solution of v²−3s²=−2 with v≥5. Set h=(v²−1)/4 and c=36h²+48h+13. Then (1,4,c) has four distinct positive inputs

    h,  3h+2,  9h²+12h+2,  12h²+12h+2.

Over the rational conic v²−3s²=−2 the generic Mordell–Weil rank is exactly four. These are the only fixed rational functions x(h) that yield a positive integer and a square product at infinitely many integral Pell parameters. There is no degree or height cutoff, and the arithmetic hypothesis alone forces a section over the conic.

The recurrence (v,s)↦(2v+3s,v+2s) from (1,1) gives infinitely many increasing odd pairs. The first four coefficient values 1597,295933,57214093,11096515597 already occur in the 457-model record list. The next coefficient 2152628889853 has inputs 244530,733592,538157222462,717541985162. The following coefficients are 417598379930173 and 81011925720883597. [Source models](../../pell-secant-orbits/source-models.json)

## Independent points in four character subspaces

Write A=4h+1, B=3(4h+3). The conic function field is the biquadratic field K=Q(h)(√A,√B), with √A=v and √B=3s. The linear factors have different simple roots, so the two signs vary independently. For the four displayed representative abscissas x, the last column gives R with (1+x)(1+4x)(1+cx)=dR².

| x | d | R |
|---|---|---|
| 0 | 1 | 1 |
| h | A | (h+1)(6h+1) |
| 3h+2 | B | 9(h+1)(2h+1) |
| 12h²+12h+2 | AB | 3(2h+1)(12h²+14h+3) |

The additional regular positive input is (c−5)/4=9h²+12h+2, since 1+cx=(1+x)(1+4x) there. The nonconstant positive inputs have the displayed distinct increasing order for h≥6.

The split model has X=4c(1+x), Y=4cy and ordered roots 0,p=3c,q=4(c−1) at the positive Pell parameters. At h=6 the roots are 0,4791,6384. Good-reduction counts 8 at 5 and 20 at 13 show that the rational torsion is exactly the four branch points including infinity. Every displayed representative specializes with nonzero ordinate. The four generic points are nontorsion and the character projections for the two signs place them in four different one-dimensional characters. Applying the four character sums to a putative rational relation proves their independence. Specialization at this good fiber also injects the generic torsion, so E(K) has exactly its two-torsion.

## An injective specialization giving the upper bound

Parametrize the conic by t=(s−1)/(v−1). With D=1−3t² and H=3t(1−t)(3t−1), one has

    v=(−3t²+6t−1)/D,  s=(1+3t²−2t)/D,  h=H/D².

Put F=(6H+4D²)²−3D⁴. Scale the split coordinates by D⁴ and D⁶. The three differences of roots, up to sign, are 3F, 4(F−D⁴), F−4D⁴. The first is three times a primitive irreducible octic. The second is 48 times the product of the irreducibles

    3t²−3t+1,  3t²+1,  9t⁴−27t³+30t²−9t+1.

The third is nine times a primitive irreducible octic. At t=3 the five primitive factor values in this order are 2014672,19,28,244,20752. Outside the constant primes 2 and 3 their square classes have disjoint, nonempty supports {11,11447},{19},{7},{61},{1297}. Consequently every nonconstant squarefree divisor of any product of two root differences has nonsquare specialization, including all possible constant factors. The j-invariant is nonconstant because the Legendre root ratio varies with c. Gusić–Tadić’s injectivity theorem therefore applies. [Theorem 1.1](https://arxiv.org/abs/1409.7189)

After scaling the specialized coordinates by 16 and 64, the roots are 0,377751,389424. Full split two-descent at infinity and 2,3,7,11,19,61,1297,11447 gives rank upper bound four. Combined with the four independent character directions this proves exact generic rank four. Each of the four quadratic twists over Q(h) consequently has rank one.

## The primitive generator in each twist

For twist factor d in {1,A,B,AB}, use X_d=dX, Y_d=d√d Y. Its roots are 0,dp,dq. On the base surface the six simple roots of c(c−1)(c−4) give six fibers of type I₂. Infinity is good, since the three normalized roots there are 0,108,144. The four surfaces have Euler characteristics χ=1,2,2,2. The linear twists each add I₀* at the finite zero and at infinity. The quadratic twist AB adds I₀* at both finite zeros and remains good at infinity.

Write P for the representative in each twist. The finite abscissa 4dc(1+x) is polynomial. Its degree relative to 2χ gives the intersection with the zero section at infinity. At an I₂ fiber the nonidentity component contributes 1/2. At an I₀* fiber every nonidentity component accessible to a section contributes 1. The table counts these intersections and gives the resulting Shioda height 2χ+2(P·O) minus the component corrections. [Elliptic surface height pairing](https://arxiv.org/abs/0907.0298)

| d | χ | Nonidentity I₂ fibers | Nonidentity I₀* fibers | P·O | Height |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 0 | 0 | 1 |
| A | 2 | 3 | 1 | 0 | 3/2 |
| B | 2 | 3 | 1 | 0 | 3/2 |
| AB | 2 | 2 | 2 | 1 | 3 |

Indeed the colliding root is 0 at c=0,1, and it is 3dc at c=4. For each twist the counts follow from the common roots of the corresponding polynomials. Each finite I₀* zero gives singular reduction for the representative. In the linear twists the normalized X coordinate at infinity is nonzero, so the specialization is a smooth nonidentity point of the additive identity component there. All section heights lie in (1/2)Z from the listed fiber types. The four positive heights in the table cannot be an integer square ≥4 times any positive half-integer. Each displayed representative thus generates its rank-one twist modulo torsion.

## Exhaustion of rational functions of h

A rational function of h that is integral at infinitely many unbounded integer h must be polynomial. After division into polynomial and proper rational parts, clear a fixed denominator in the polynomial coefficients. At the integral values the corresponding proper part is integral and tends to zero, so it vanishes identically.

Let W(h) be the resulting polynomial (1+x)(1+4x)(1+cx). A zero polynomial yields no positive marks. If W is nonsquare in the geometric function field Q̄(t), normalize the geometrically irreducible double cover y²=W(h) of the conic. At both geometric points at infinity, v has a simple pole and h=(v²−1)/4 has a double pole. The order of W is consequently even there. Each infinity splits geometrically into two points of the double cover, leaving four deleted points above infinity. Siegel’s theorem gives only finitely many integral (v,s,y); fixed coefficient denominators may be inverted. Singular affine points form a finite exceptional set. If W becomes a square after extending the constants, factor it in the rational parameter field Q(t). All irreducible factors have even order, so W=kR(t)² for a rational constant k. A nonsquare k permits rational square values only at zeros or exceptional poles. Thus infinitely many positive integral marks imply W is already square in K.

For a section over K with abscissa in Q(h), each Galois automorphism either fixes it or negates it, since it fixes the abscissa. Each nontorsion section therefore belongs to one of the four twists and has the form nP+T, with T a rational branch point or the identity.

For polynomial x the normalized twist abscissa 4dc(1+x) is polynomial. Thus nP+T can meet the zero section only at infinity.

- On the linear twists the reduction of P at infinity has infinite order in the characteristic-zero additive smooth group. Every nonzero two-torsion section lands outside this identity component, as the formal and additive groups there have no nontrivial torsion. Hence nP+T has zero intersection with O for n≠0, and n²·3/2≤4 forces |n|=1.
- On the AB twist P is in the formal group at infinity with intersection multiplicity one. Multiplication by any nonzero integer preserves this multiplicity in characteristic zero. A nontrivial two-torsion translate specializes to a different point on the good fiber. Hence n²·3≤4+2, giving |n|=1.
- On the untwisted surface P reduces at infinity to the right branch point T_q. The translate P+T_q has x=(c−5)/4 and X=c(c−1), so its formal intersection multiplicity is one. For any nonzero n only T=nT_q can put nP+T in the formal group, again with multiplicity one. Thus n²≤2+2, giving |n|≤2. For |n|=2 equality requires T=O. The double has X=(c+3)²/4 and x=(c−1)(c−9)/(16c), with a finite pole at c=0.

The two translations by the left and middle branches send a point from X>q to the bounded real component, where x<0. Right-branch translation acts on the target abscissa by x↦(c−5−4x)/(4(cx+1)). For each nonconstant positive representative this is below one for all sufficiently large h. For x=0 it is the regular fourth input. Pure torsion gives no positive input. This proves the claimed complete set of recurring rational formulas in h.

Run `python verify-sections.py` and `node verify-specialization.mjs` from this directory. The first checks the factors, twists, component incidences, marked identities and nine explicit Pell examples. The second recomputes the independent specialized rank bound.
