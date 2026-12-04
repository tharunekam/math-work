# Two integral involution pairs with only their smallest mark bounded

For distinct positive integer slopes a,b,c, fix one slope c and put K=ab−c(a+b). The function q(t)=t(1+ct)/[(1+at)(1+bt)] has its second inverse value u=(1+ct)/(Kt−c). For two positive integral inverse values x,y one has K>0, Kxy−c(x+y)=1, so c is the smallest coefficient and gcd(x,y)=1. If one is a square-product mark for the cubic then the other is precisely when y/x is a rational square, because q(t)/t=(1+ct)/[(1+at)(1+bt)]. In the coprime integer case this requires both x and y to be perfect squares.

Suppose two disjoint pairs of such marks are (m²,n²),(p²,q²), m their overall least square root and m<p<q. The equality K/c=1/m²+1/n²+1/(cm²n²) exceeds 1/m². Its second expression is ≤1/p²+(p²+1)/(p²q²). Therefore p²<2m² and (p²−m²)q²<m²(p²+1), so both p,q range over finite lists independent of n or the coefficients. The first inequality follows from q>p, the integrality of p² and 2m², and the impossibility p²=2m². The pair p,q is coprime.

Put X=m², P=p²q², S=p²+q² and J=XS−P. The two pair equations give

    (Jc+X)n² = P(cX+1),
    (Jc+X)(PX−Jn²) = P(p²−X)(q²−X).

In particular both factors in the second identity are positive because Jc+X=P(cX+1)/n². J=0 would imply S|P although gcd(P,S)=1 and S>1. Positivity and integrality of K impose c≥(P−1)/S, and more sharply c≡−S⁻¹ mod P. For J<0 only positive c with c|J|<X need be considered. For J>0 the function P(cX+1)/(Jc+X) is strictly increasing and tends to PX/J from below; its derivative has positive numerator P(X²−J)=P(p²−X)(q²−X). Starting at the least positive admissible residue c₀ gives a finite interval for n², after which reconstruct c=(Xn²−P)/(PX−Jn²) and check K explicitly. This retains every possible pair, even with all three other roots and all coefficients unrestricted.

The optimized source first applies the rational lower bound c≥(P−1)/S. A binary floating-point square root seeds the upper candidate for n; two exact BigInt comparisons correct it to the largest h satisfying J h²<PX. All acceptances and exclusions depending on this root use exact integers. Products in the small m,p,q loop are exactly representable in the supported range 1≤m≤1000, which the source also checks. The alternate divisor mode enumerates all divisors of the right-hand side of the second identity and recovers candidate c, checking the original two pair equations. This independent route closed all m≤24 cases. A two-pair unrestricted-mark positive control is x,y=6,31 and 7,18 with K=1,c=5. A second fixture checks both equations on actual square marks with positive rational K,c. Neither fixture is presented as an integral-coefficient square-mark solution.

Any positive (c,K) would immediately give N=c²+K=(a−c)(b−c)=(Kx−c)(Ky−c). All possible coefficient pairs and marked pairs follow from positive divisor pairs of N. Writing U=Kx−c,V=Ky−c, direct expansion gives F(x)=y U² [(a+b)xy+x+y] and F(y)=x V² [(a+b)xy+x+y]. Here F(t)=(1+at)(1+bt)(1+ct). Since x,y are squares, the common bracket must be square. The routine verifies the original products independently for every retained output.

The inverse.js command accepts inclusive lower and upper m, and an optional third argument divisors for the independent, slower implementation. Every live range is disjoint except the separately requested small oracle. All conclusions concern this involution pairing; arbitrary six-mark models may have no such pair.
