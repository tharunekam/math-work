# Independent review of fixed-j finiteness

The proof establishes effective finiteness for each fixed positive odd j in the stated branch, with p²r² as ordinary cofactor and d>0. I found one incorrect leading coefficient at an unused stage. It has no effect on finiteness, the stages requiring modular witnesses, or the witness primes.

## Corrections and checks

**The exceptional first coefficient.** For j=11, s=3, h₁=1, the formulas give

    D₁(t) = (11t+30)(t+3)+(t+11)² = 12t²+85t+211.

Thus Dᵢ has degree 2i for every i, with leading coefficient 12 at i=1 and 11 for i≥2. This first stage has k₁=t+3 even for odd t, so it is discarded before any polynomial division. The degree-14 domination at stage 7 and the denominators at stages 2, 4 and 6 still use coefficient 11.

**Higher Euler exponents.** For e≥5 use k¹⁵<2C⁵ and C≤Aⱼk with Aⱼ=4j+(1+j)². Indeed α≤j(k+3) and (d+j)²/k≤k(1+j)² when 1≤d≤k. It follows that k¹⁰<2Aⱼ⁵, an explicit finite bound. Bounded k bounds d, w=p+r−1 and M. The earlier Euler identities bound q and qᵉ for each such M,k.

**Finite boundary cases.** The sign F(x,x)<0 puts the diagonal strictly between the roots of the monic quadratic in the larger coordinate. Replacing that coordinate decreases the maximum and, if the new coordinate is positive, reverses the order. The nonpositive endpoint cannot sit in the h coordinate, because F(k,−s)>0 for s≥1, and s=0 would imply odd d equals k(k+1). For k=−s the boundary equation has coefficient (s−2)h−1 multiplying d. For s=0 it gives (2h+1) dividing 2j−1. For s=1 it gives h+1 dividing j−1 when j>1. For s≥3 the coefficient is nonnegative. If positive, the brace on the other side must be strictly negative, whence h(h+s−j+1)<0 and h+s<j−1. If the coefficient is zero, h=1, s=3, and the remaining brace is 11−j. These cases are exhaustive. The fixed-j proof invokes the separate j=1 exclusion in its s=1 case.

**The stage cutoff.** In each nonconstant boundary family the first positive stage has k₁>h₁>0. The root changes alternating first h and then k give the unique ascending walk. For example the change in h exceeds the old k because dk+2d+j−1−h>0. From h_new>k, the next k_new exceeds h_new by d h_new−1−k>0 here. For d=1 the previous inequality even gives h_new−k≥3. The original required orientation k≥h is strict by F(x,x)<0.

For s=2, d is monic of degree two in t and k₁ is monic of degree three. At stage i the next h and k have degrees 4i+1 and 4i+3. Thus Dᵢ has degree 4i+1 with positive leading coefficient j. Clearing the denominator in Hⱼ(d) gives (α−β²) times the square of a polynomial of degree at most five, plus terms of degree at most six. Hence deg Hⱼ≤12 and deg Hⱼ(d(t))≤24. At stage 6 the degree of D is 25. Both D₆±Hⱼ(d(t)) are eventually positive and their roots have effective bounds. Later admissible stages increase D. The finitely many smaller t have fixed d, and then the nonzero value of Hⱼ(d) bounds k. In the exceptional branch kᵢ is monic of degree 2i−1 and the corresponding stage 7 has degree 14>12.

**The real-root issue.** There is no requirement to take a square root of a potentially negative discriminant. For every real t, the seed satisfies the conic equation identically, and both Vieta root changes preserve that polynomial identity. With w=(k+2)d+3k+j, set p=k+1+h and r=w+1−p. Direct multiplication gives

    p+r=w+1,      pr−[(k+1)w−d]=−F(k,h).

Thus p,r are actual real polynomials and pr=V. The identity Dᵢ=(k+1)M−kS holds without positivity assumptions on k,p,r, using M=(pr)² and S=(p²+p+1)(r²+r+1). The combination Dᵢ(M−1)+Pᵢ(S−M)=(M+1)S−2M is exact. For pr≠0 the right side is at least |pr|(|pr|−1)². To vanish, |pr| must be 1 and both factors x²+x+1 must attain equality with |x|. Each equality requires x=−1. At p=r=−1 one has Dᵢ=1. For pr=0 the right side is strictly positive. Consequently a real root of Dᵢ cannot be a root of Pᵢ. In the s=2 branch Dᵢ has odd degree and hence a real root. Its remainder in the division of Pᵢ by Dᵢ is nonzero. Clearing fixed rational denominators preserves the necessary divisibility at integer t. Effective root bounds on R and Dᵢ±R then imply 0<|R(t)|<Dᵢ(t) for all sufficiently large t, ruling out those parameters.

**The exceptional modular rows.** For odd t, the h changes preserve odd parity and every k change switches parity. Only even-numbered stages have odd k. Independent exact evaluation returned (D,P) residues (0,1) at stage 2 modulo 3 with t=1, (0,2) at stage 4 modulo 7 with t=3, and (0,1) at stage 6 modulo 3 with t=1. For precisely these stages the leading coefficient of Dᵢ is 11, so a polynomial quotient over the rationals can have only powers of 11 in its coefficient denominators. Such a quotient would reduce modulo 3 or 7 and contradict the corresponding row. The same eventual-remainder bound applies.

The accompanying check_exception.py uses the Python standard library to replay the exceptional rows, the first-stage correction and the polynomial reconstruction on the degree-check sample. The argument interchanging evaluation and the conic identities for all real parameters is algebraic, independent of that sample.
