# Reciprocal-band reconstruction and an all-degree six-band gap

This extends W104/W23's quadratic/cubic inverse chart and reciprocal-carry-chart. It is a restricted necessary condition for four-uniform permutation powers, not the registered universal theorem.

Let h>=2, q=2^h, Q=q^3, S=q^2-q+1 and T=q+1. Assume the restrictions to degrees 2h and 3h are inverse Frobenius rotations. Normalize as in reciprocal-carry-chart/PROOF.md: d=(Q-1)T*s-1, 1<=s<=S. Exclude s=S (inversion). For a unit, its reciprocal coordinate t is uniquely determined by 2Tst+s+t=0 mod S, with 0<t<S. Set k=2h-v2(s), l=2h-v2(t), A=2^k, B=2^l, s=q^2 a/A, t=q^2 b/B, a,b positive odd with a<A,b<B. The exact binary complementary weights are h+1+k and h+1+l. The earlier gap establishes k+l>=h+2. We use it as an ordinary mathematical prerequisite.

## Exact fixed-band reconstruction in O(4^c) arithmetic operations

Let c=k+l-h>=2, R=AB=q*2^c. Put P=B*a+A*b, C=P-4ab, E=2ab-P. The earlier congruence gives q*C+E=0 mod S. Since C,E are even and S is odd, write q*C+E=2mS for an integer m. Then E=2m-2u q and C=2m(q-1)+2u for an integer u (first E=2m mod q, then C even forces the quotient to be even). Consequently

    ab=q(u-m)-u,  P=2q(2u-m)-2(u+m).                 (1)

Writing a/A and b/B in (0,1) shows -2R<C<R and -R<E<0 (or evaluate the bilinear expressions at the rectangle corners). For q>=4, these inequalities give -2^(c+1)<m<2^c: indeed q(2q+1)<4S and q^2<2S. Also -2^c<u<2^c, from m/q<u<m/q+R/(2q). Thus an exact enumeration of (m,u) in these fixed ranges suffices, independently of h. For each choice, compute P and p=ab from (1); X=B*a and Y=A*b are the two roots of X^2-P*X+R*p=0. Test the nonnegative perfect-square discriminant and positive integral roots, and recover l=v2(X), k=v2(Y), a=X/2^l,b=Y/2^k. Test all two orders, k+l=h+c, 1<=k,l<=2h, a<2^k,b<2^l, s,t in (0,S), and the original reciprocal congruence. That congruence forces the unit condition, since any common prime divisor of 2Ts+1 and S would divide s and thus 1. This is an exact bijective reconstruction up to swapping orientations, with no search over the full chart.

## Uniform exclusion for 2<=c<=6 except the sharp pair

**Theorem.** For every h>=6 the only noninverse unit reciprocal pair with k+l<=h+6 is the unordered pair s=q^2/2, t=q(q-1)/2 from the earlier sharpness construction. In particular the c=2 minimizer is unique for all h>=2.

Proof for h>=26 (more generally the large-h arguments below hold for h>=3c+8). Order k<=l. If k=1 then a=1, s=q^2/2 and the unique inverse is the sharp pair; so take k,l>=2. A,B are divisible by 4; E=2 mod 4, C=0 mod 4. Therefore m,u are odd. Since q>=2^(c+1), the bounds above give 1<=u<=2^(c-1) and |u+m|<2^(c+2). We divide into two cases.

### Small minimum k<=c+2: quadratic norm obstruction

Set D=A-4a and N=D^2+2aD+4a^2=A^2-6Aa+12a^2=(A-3a)^2+3a^2>0. The original reciprocal congruence, multiplied by A and reduced with q^2=q-1 mod S, is
    (2aq+D)t=-a(q-1) mod S.
Multiply by the conjugate D+2a-2aq to obtain
    Nt=aD-a(D+2a)q+J S
for an integer J. Since 0<t<S, |aD|<3A^2, |a(D+2a)|<=A^2, q+3<S and N<=7A^2, one has |J+aD|<12A^2.

Now t is divisible by 2^(2h-l)=2^(h+k-c). Reduction of the identity for Nt modulo 2^min(h,h+k-c) gives J+aD=0 modulo this power of 2, because q=0 and S=1 modulo it. The modulus is at least 2^(h+1-c)>=2^(2c+9)>12A^2, using h>=3c+8 and k<=c+2. Thus J=-aD and Nt=aq(-Dq-2a).

The rationalized equation alone is insufficient if N is not a unit modulo S; we now use the ORIGINAL congruence. The exact polynomial identity is
    (2aq+D)aq(-Dq-2a)+Na(q-1)=-aS(N+2Da q).
Since the left side equals N*((2aq+D)t+a(q-1)), the original congruence implies N divides 2Da^2 q. Any odd prime dividing N is coprime to a (N=A^2 mod a), and coprime to D (N=4a^2 mod D). Hence N is a power of two. For A divisible by four and a odd, N/4 is odd, so N=4. From (A-3a)^2+3a^2=4, a=1 and A=4 (the A=2 solution was already treated). But then D=0, Nt=-2q<0, contradiction.

### Large minimum k>c+2: equal split and a short Pell-type obstruction

By (1), P is divisible by 2^k, so 2(u+m) is also divisible by 2^k because k<=h (as k+l=h+c, h>=c). The bound |u+m|<2^(c+2) forces u+m=0. Thus P=6u q and ab=2u q-u. If k<l then v2(P)=k from odd a,b, whereas v2(6u q)=h+1, contradiction. Hence A=B. Put V=q/A=2^((h-c)/2) and x=(a-b)/2. The sum and product give
    x^2=V^2*u*(9u-2^(c+1))+u.                    (2)
Because P<2R, u<2^c/3. Since V>=2 and the coefficient in (2) cannot be negative, u>2^(c+1)/9 (equality impossible for odd u). Also u=1 mod 8, since V is divisible by 4 and x is odd. The only possibilities in c=2,...,6 are:
* c=2: u=1; x^2=V^2+1, strictly between V^2 and (V+1)^2.
* c=3,4: no such u.
* c=5: u=9; x^2=153V^2+9. Take |x|>3. The product (|x|-3)(|x|+3)=153V^2 has one factor of 2-adic valuation exactly 1 (their difference is 6), hence the other is at least V^2/2. But both are <13V+3<V^2/2 for V>=32.
* c=6: u=17; x^2=17(25V^2+1). Therefore 17 divides x and 25V^2+1=0 mod 17. Powers of 4 modulo 17 are exactly 1,4,16,13; none makes 25V^2+1 zero. Contradiction.
This completes the large-h proof.

The finite range h=2,...,25, c=2,...,6 is checked by the exact reconstruction above, and independently by enumerating the smaller coordinate's odd numerator a with k<=floor((h+6)/2), computing its actual inverse modulo S, and testing the resulting l. Both independent algorithms agree, establish uniqueness in c=2 for every small h, and exclude c=3,...,6 for h=6,...,25. The explicit small-h exceptions for h<6 are retained in the audit and are not asserted excluded here.

## Transfer to the differential-uniformity problem

The exceptional arithmetic pair is already excluded in every h>=2 by earlier W104's complete sextic theorem (9d9f803d8435babba9658d31588e916294cec47b, runs/norm-trace-census/sextic/ALL-SEXTIC.md). Indeed for s=q^2/2, the ambient exponent is -1 mod Q-1 and -q^2 mod Q+1. Multiplying by q, a Frobenius rotation, gives ground exponent -q and outer exponent 1. The earlier theorem supplies a six-input obstruction for this exponent at every h>=2, and differential uniformity is invariant under rotation and inversion of a permutation. This is an application of earlier results, not new priority on the sextic proof.

Consequently, in ambient degree 6h, h>=6, any four-uniform noninverse permutation exponent whose restrictions on both subfields (degrees 2h and 3h) are inverse rotations must have **k+l>=h+7**, or **combined complementary Hamming weight at least 3h+9**. At least one orientation has at least ceil((3h+9)/2) zero bits. This remains necessary under additional compatible inverse restrictions. It does not prove that every remaining exponent fails, nor does it imply the inverse restrictions in dimensions where those subfield classifications are still open.

Exact supplementary reconstruction profiles through c=8 include h=6,7,8,9,10,11,12,14,16,18,20,22,24,28,32,40,48,64,128,256. This is finite arithmetic evidence only outside the proved c<=6 range. All original W104/W23 ownership and publication gates remain separate.
