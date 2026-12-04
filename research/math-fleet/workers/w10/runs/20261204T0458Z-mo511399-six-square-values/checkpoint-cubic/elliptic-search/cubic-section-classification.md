# Cubic polynomial sections

For fixed rational 0<|k|<1 the family in affine-section-classification.md has no cubic polynomial x(u) with F(x) a square in Q[u].

Change the parameter from u to v=b. Then c=1+m v(v−Z), with Z=−(k+2)/k and m=k²(1−k)/(1+k). The places b=1, c=1 and c=b are respectively {1}, {0,Z}, and {P,Q}, where P=1/k² and Q=(1+k)/(1−k). These five places are distinct in the rational range under study. Coincidence of P and Q would require k³+k²+k−1=0, which has no rational root.

Put the three factors in the order A=1+x, B=1+vx, C=1+cx. Every root of a factor with odd multiplicity occurs in exactly one other factor with odd multiplicity, since F is square and none of the five collision places are shared by all three factors. Thus A's odd roots form an odd subset of {1,0,Z}. B's odd roots are its share of A's roots, which is {1} if 1 is selected and empty otherwise, together with a subset of {P,Q}. This total is even. There are two possibilities.

**Three odd roots for A.** Then x=−1+r(v−1)v(v−Z). Exactly one of P,Q, say q, is an odd root of B along with 1. Dividing B by v−1 leaves the cubic r v²(v−Z)−1. Its other root s must be repeated, so its derivative shows s=2Z/3; zero is impossible. The sum of the three roots gives q=−Z/3=(k+2)/(3k). Equating this to P gives k=1 or −3. Equating it to Q gives 2k²+2k−1=0. None apply.

**One odd root for A.** Write x=−1+r(v−z)(v−w)² with z in {1,0,Z}. The repeated root w is rational because the square part is a quadratic over Q with a double root. If B has two odd roots p,q, then B=r(v−p)(v−q)(v−s)², and matching coefficients gives

- d=(z−p−q)/2 and s=w+d by the coefficient of v³.
- 2dw=pq+2(p+q)d+d² by the coefficient of v². The case d=0 is impossible since pq≠0.
- r=1/(pqs²) from the constant coefficient. The linear coefficient must satisfy −1−rzw²+r((p+q)s²+2pqs)=0.

All unknowns are now explicit functions of k. The possible labels (z;p,q) are exactly (1;1,P),(1;1,Q),(0;P,Q),(Z;P,Q). For the first two the linear coefficient agrees identically, and the quotient C/(v−q) must be a scalar multiple of a quadratic square. Fitting its monic quadratic square from its top three coefficients gives the gcd of the two remaining residual numerators: 1 in the first case, (k−2)(k+1)² in the second. For (0;P,Q) the numerator of the linear residual has, apart from k(k−1), factors k³+5k²+5k−1 and k⁴−k³−k²+k−2. Neither has an allowed rational root. For (Z;P,Q) the remaining rational candidate is k=1/3. It gives x=(v+5)(4v²−36v−7)/882, and F(x) has squarefree nonconstant factor 4v²+28v+121. This eliminates the case.

If B has no odd roots, z is 0 or Z. Since B(0)=1, B=(av²+dv+1)² for some a,d in Q. Compare powers in B=1−v+r v(v−z)(v−w)². The coefficients of v⁴,v³,v² give r=a², d=−a(z+2w)/2 and 8=a z(4w−z). In particular z=Z≠0. The remaining coefficient then gives (4w−z−2)²=4(1−z). Set n=(4w−z−2)/2; thus z=1−n², k=2/(n²−2), |n|>2, w=(z+2+2n)/4 and a=8/(z(4w−z)). Now C/(v−z) is quartic; matching a monic quadratic square gives two residuals whose numerator gcd is 1. The code computes all the indicated polynomial gcds, checks leading and exceptional denominators, and tests the isolated candidate directly.

This covers every cubic polynomial globally in u, without any assumption that the associated elliptic point lies in a particular subgroup. An even-degree positive-degree polynomial x cannot give a square because F(x) has degree 3 deg(x)+3. As a result, any further nonconstant polynomial section has degree at least five.
