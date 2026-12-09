# Half-slope threshold for the reciprocal chart

This sharpens the sufficient threshold h>=3c+8 in PROOF.md and MERSENNE-FACTOR.md to h>=2c+2. Retain the earlier W104/W23 credits and the inverse-Frobenius assumptions in degrees 2h and 3h. This is a necessary arithmetic obstruction, not universal H4.

Use exactly the chart notation of PROOF.md: q=2^h, S=q^2-q+1, s=q^2*a/A, t=q^2*b/B, A=2^k,B=2^l, a,b positive odd numerators below A,B, k<=l, k+l=h+c, c>=2. Let R=AB=q*2^c, P=B*a+A*b, C=P-4ab,E=2ab-P. The reciprocal condition gives qC+E=2mS and E=2m-2uq, C=2m(q-1)+2u for integers m,u, hence ab=q(u-m)-u, P=2q(2u-m)-2(u+m). Assume h>=2c+2. The k=1 case is precisely the known sharp pair, excluded by the earlier sextic theorem; below take k>=2.

## Stronger exact bound on u+m

Eliminating m gives
    2S(u+m)=(2q-1)P-6q ab.
Set alpha=a/A, beta=b/B. Since k<=h, alpha lies in [1/q,1-1/q], beta in [0,1]. The expression on the right divided by R is the bilinear function (2q-1)(alpha+beta)-6q alpha beta. Multiplying by q, its four rectangle-corner values are
    2q-1, 2q^2-3q+1, 2q^2-5q-1, -2q^2+2q+1.
Each lies strictly between -2S and 2S for q>=4. A bilinear function on a rectangle is a convex combination of its four corner values, so |u+m|<2^c. Since 2^k divides P and q, 2^k divides 2(u+m). If k>=c+1, this forces u+m=0.

## Stronger norm obstruction for k<=c

Take D=A-4a, N=(A-3a)^2+3a^2=A^2-6Aa+12a^2. The earlier exact rationalization gives
    Nt=aD-a(D+2a)q+J S
for an integer J, with the original congruence (2aq+D)t+a(q-1)=0 mod S. Rearranging without approximation,
    J+aD=Nt/S+aD+(2a^2 q-aD)/S.
Here 0<t<S, -3A^2<aD, and 2a^2 q-aD can be negative but exceeds -A^2 (indeed it is positive since 2a q>D for q>=A). For an explicit bound, D<=A and a>=1, q>=A, so the numerator is positive. Thus J+aD>-3A^2. On the other side,
    J+aD < N+aD + (2q+3)A^2/S
          <= (4A^2-11A+8)+4A^2/q
          <= 4A^2-7A+8 < 4A^2.
The quadratic A^2-5Aa+8a^2 is convex on [1,A-1], and at A>=4 its maximum there is 4A^2-11A+8. The inequality q(2q+3)<=4S follows from 2q^2-7q+4>=0 for q>=4. In particular |J+aD|<4A^2.

As t is divisible by 2^(2h-l)=2^(h+k-c), and k<=c, reduce the norm identity modulo that power of two. Since q is zero and S=1 there, J+aD is zero modulo it. The assumption h>=2c+2 gives h+k-c>=2k+2. Its modulus is at least 4A^2, so J=-aD. Thus Nt=aq(-Dq-2a). As in PROOF.md, multiplying the original congruence by N and using the exact identity
    (2aq+D)aq(-Dq-2a)+Na(q-1)=-aS(N+2Da q)
shows N|2Da^2 q. No odd prime dividing N can divide a (N=A^2 mod a) or D (N=4a^2 mod D), so N is a power of two. Since A is divisible by 4 and a odd, N/4 is odd; hence N=4. The positive norm expression forces a=1,A=4 (A=2 already excluded), D=0, and Nt=-2q<0, contradiction.

## Consequences

Therefore every nonsharp pair with h>=2c+2 has k>=c+1 and m=-u. Then P=6uq>0 and ab=u(2q-1), so u>0. If k<l, v2(P)=k<=h but v2(6uq)>=h+1, impossible. Hence k=l=(h+c)/2. Put j=(h-c)/2 and V=2^j; the identical equation and bounds of MERSENNE-FACTOR.md follow: x=(a-b)/2, x^2=u(9u-2^(c+1))*V^2+u, 2^(c+1)<9u, 3u<2^c, u=1 mod8. Indeed j>=2, x odd by a+b=6uV; positivity of x^2 gives the lower bound since V^2>u is not needed: if 9u-2^(c+1)<=-1, then x^2<=u(1-V^2)<0. Equality is impossible by parity. The exact Mersenne divisor parametrization thus applies throughout this enlarged regime.

If every prime factor of 2^(h+1)-1 is 1 modulo 3, the factorization obstruction rules out the entire regime except the sharp pair, which the previous sextic theorem already excludes from four-uniformity. With C=floor((h-2)/2), h>=6, any qualifying noninverse reciprocal pair under the two inverse-subfield assumptions has c>=C+1, giving combined complementary Hamming weight >=3h+C+3. This approaches slope 7/2 in h, compared to 10/3 from the older threshold. Applies to h=3^r-1 and odd Mersenne prime exponents as previously proved. Examples h=80 (n=480): 282; h=728 (n=4368): 2550; h=520 (n=3120): 1822. These are conditional necessary bounds, not differential-uniformity classifications.

The local direct inverse enumeration over h=6..28 tests every possible smaller numerator in the enlarged range, comparing with independently reconstructed factor pairs. 2,696,297 candidates, 2,637,461 units, 1,579 divisor pairs. All comparisons agreed. Full theorem is ordinary mathematics only; no Lean verification or official filing claimed.