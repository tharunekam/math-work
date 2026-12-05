# Effective enumeration of the common square class

Fix coprime positive integers p<q and order the finite branch roots as 0,p,q. Consider a normalized marked abscissa T=N/D>q, in lowest terms, arising from any rational origin which produces a positive integral coefficient triple and a positive integral square input. Assume the three numbers T,T−p,T−q represent the same rational square class. This includes the appropriate points of the doubling subgroup on a fixed split Weierstrass model. The following finite algorithm depends only on p,q and includes all quadratic twists.

The common squarefree kernel of the positive integers N,N−pD,N−qD divides their gcd, which equals one since gcd(N,D)=gcd(p,q)=1. Write
$$
 N=u^2,\qquad N-pD=v^2,\qquad N-qD=w^2,\qquad u>v>w>0.
$$
The necessary quasi-integrality inequality proved in FixedIsogenyClass.md is q(q−p)D²<pN. If h=u−v and j=u−w, then h u < h(u+v)=pD and j u < qD. Squaring and combining the inequalities gives
$$
 q(q-p)h^2<p^3,\qquad q(q-p)j^2<pq^2 .
$$
Eliminating D gives 2u(pj−qh)=pj²−qh². In fact j/h=(q/p)(u+v)/(u+w)>q/p, so the division is legal. Each pair of positive integer gaps in the indicated finite rectangle gives at most one rational point T. For each retained T, two exact integer quotients recover all possible origins and all primitive targets. The case of nonprimitive coefficients is recovered by dividing the primitive input by any allowable common row scaling.

For a practical implementation reduce j/h=J/H with gcd(J,H)=1. Write m=pJ−qH>0, A=q(q−p), α=pJ²−qH², and K=4HJ(J−H)m. Then T=α²/K, and w>0 is equivalent to m²<AH². The three raw numerators for T,T−p,T−q over K are squares of α, α−2Hm, α−2Jm, respectively, the last with either sign. Thus g=gcd(α,2m) is the gcd of the three raw square roots. Because p,q are coprime, gcd(α²,pK,qK)=gcd(α²,K)=g². Consequently N=(α/g)², D=K/g² and the actual square gaps are h=2Hm/g and j=2Jm/g.

For fast enumeration put d=gcd(α,m)=gcd(m,qH(J−H)). As gcd(m,q) divides q, gcd(m,H) divides p, and gcd(m,J−H) divides q−p, the integer d divides pq(q−p). For each such divisor write m=td. Then tH≤h because g≤2d. The congruence qH≡−td modulo p determines H modulo p. Enumerating these congruence classes, checking gcd(α,m)=d and applying the original positivity/quasi-integrality tests gives exactly the same set.

Two independent enumerations agreed for every coprime 0<p<q<160. Across all 7,805 oriented shapes with q≤160 the direct search checked 196,378 reduced slopes, found 1,690 candidate abscissas satisfying quasi-integrality, and tested 5,307 origin quotients. None gave a positive marked normalization. As a positive control, (p,q)=(3375,3584) gives seven candidate abscissas, 740 tested origin quotients and the one normalized model (1,16,225), marked at n=3.

Run `python common_class_effective.py --height 160`. The equivalent faster enumeration accepts `--fast`. An individual curve shape is supplied with `--roots p q`.
