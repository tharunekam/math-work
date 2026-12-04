# Additive coordinates on the positive Fermat arc

Fix a real nonzero gap D. Use affine points P=(l,k) with k³−l³=D, origin O=[1:1:0], and inverse (−k,−l). The affine real locus is the continuous graph l=∛(k³−D), and O closes its two ends to a circle. The holomorphic differential dk/l² is the plane cubic residue differential up to a constant, so translations preserve it. At l=0 it equals dl/k², and at infinity, in the parameter t=1/k, it is −(1−Dt³)^(-2/3)dt. The oriented integral

    L_D(k) = ∫_k^∞ |t³−D|^(−2/3) dt

therefore induces an additive coordinate modulo the total positive period T. Its scale is fixed by this formula.

Here is a period calculation independent of flex counting. Put d=|D|^(1/3). For D>0 substitute t=du. Each of the three intervals (−∞,0), (0,1), (1,∞) in u contributes (1/3) B(1/3,1/3)/d to T. On the first interval use v=(−u)³/(1+(−u)³), on the second use v=u³, and on the third use v=u^(−3). Reflection in zero exchanges the integrals for D and −D. Hence T=B(1/3,1/3)/d. The positive arc l,k>0 is k>d for D>0 and k>0 for D<0. In both cases L_D gives exactly (0,T/3) with reversed k-order.

Suppose two unordered positive upper pairs have equal group sums on the same gap. Both sums of real logarithms lie in (0,2T/3), so they agree in R. If the pairs have a shared root, their other roots coincide by strict monotonicity. Otherwise equality forces the outer two of the four ordered roots against the inner two, with coincident inner roots permitted. Write x<y≤z<w. The equality reads

    ∫_x^y f_D = ∫_z^w f_D,     f_D(t)=|t³−D|^(−2/3).

On the common positivity domain, for E>D the ratio f_E/f_D is strictly decreasing. Its mean with density f_D on the left interval is strictly larger than on the right. Hence these same distinct pairs cannot agree at a second gap. The same reasoning compares a two-point sum with one positive old point c, treating its missing partner as O at k=∞. In that case c<r≤s, and the intervals are [c,r] and [s,∞). Their integrals converge and strictness holds as before. Finally, three positive logarithms have sum strictly between 0 and T, excluding a sum of two positive points equal to the negative of a positive point.

## Mixed traces

Let the old upper root be c>0 and the two others be r≤s. Assume all lower roots on both axes are positive, and the two new points sum respectively to 2P and 3P on their own axes, where P is the old point. Write their gaps as D and E, with old lower roots a,b.

At trace 2 the ordinary equality L_D(r)+L_D(s)=2L_D(c) holds with no wrap. Distinctness gives r<c<s. In particular r+s>2c, since f_D is strictly decreasing on the positive domain and its integrals on [r,c] and [c,s] agree. At trace 3 both sides lie strictly between 0 and T_E, so there is again no wrap. Thus L_E(r)>2L_E(c), giving L_E(c)<T_E/6. Moreover ∫_r^c f_E > ∫_c^s f_E, whereas the corresponding D-integrals agree. The same monotone ratio implies E>D and therefore b<a. The trace-3 gap is unique for fixed r,c,s: its required equality is ∫_r^c f_E = 2∫_c^s f_E + ∫_s^∞ f_E; the right-hand density is concentrated to the right of the left-hand interval. The trace-2 gap is unique by the preceding interval comparison.

For any positive point (b,c), the midpoint L_E=T_E/6 doubles to the end of the positive arc. For E>0 that endpoint has lower coordinate zero, and for E<0 it has upper coordinate zero. The coordinates of −2P before scaling by c are ((u⁴−2u)/(1+u³),(1−2u³)/(1+u³)), where u=b/c. Thus the half-arc ratio u³ is 1/2 when E>0 and 2 when E<0. As the positive point approaches infinity, u tends to 1. Consequently the strict necessary condition L_E(c)<T_E/6 reads

    c³/2 < b³ < 2c³.

These assertions concern the indicated prescribed sums. They give no general obstruction to nine-cube grids without those sums.
