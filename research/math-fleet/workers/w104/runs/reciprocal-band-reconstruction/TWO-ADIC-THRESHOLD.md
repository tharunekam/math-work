# Two-adic sharpening of the reciprocal equal-split threshold

Retain W23/W104's inverse-Frobenius hypotheses at degrees 2h and 3h and the chart and earlier sextic exclusion in PROOF.md, MERSENNE-FACTOR.md and HALF-SLOPE.md. This is conditional arithmetic, not an unrestricted differential-uniformity classification or a registered proof.

**Theorem.** For h>=8, c=k+l-h>=2 and h>=2c-2, every nonsharp normalized unit reciprocal pair has k=l. Thus the exact Mersenne factor parametrization applies throughout this widened range (previous threshold h>=2c+2). The sharp pair has k=1 and is excluded by the earlier differential theorem.

Use q=2^h, S=q^2-q+1, s=q^2 a/A, t=q^2 b/B, A=2^k,B=2^l, 1<=k<=l<=2h, odd positive a<A,b<B, 0<s,t<S. Let R=AB=q*2^c, P=B*a+A*b, C=P-4ab, E=2ab-P. As previously proved the reciprocal congruence gives
    qC+E=2mS,
    ab=q(u-m)-u, P=2q(2u-m)-2(u+m).
Set z=u+m. The bound |z|<2^c from HALF-SLOPE applies here: k<=h, and the four-corner bilinear bound only requires q>=4. Also -2^(c+1)<m<2^c and m/q<u<m/q+2^(c-1) from PROOF.md. For k>=2, m and u are odd (E=2 mod 4, ab odd). Since h>=8 and h>=2c-2 imply h>=c+1, we have q>=2*2^c; hence 0<u<2^(c-1) (u is odd and 2^(c-1) even).

## Small k: exploit the exact extra factor of four

For k>=2 put D=A-4a and N=A^2-6Aa+12a^2=(A-3a)^2+3a^2. The same conjugate multiplication as in HALF-SLOPE gives
    Nt=aD-a(D+2a)q+J S
for an integer J, and |J+aD|<4A^2. This bound needs only q>=A>=4 and q>4: indeed J+aD=Nt/S+aD+(a(D+2a)q-aD)/S, 0<t<S, |aD|<3A^2, |a(D+2a)|<A^2, (q+3)/S<=4/q, N+aD<=4A^2-11A+8, and q>=A. The key improvement is the exact rearrangement
    (J+aD)S=Nt+2a^2 q+aD q^2.                         (1)
Because k>=2, D is divisible by 4 and N/4 is odd. Put r=2h-l=h+k-c, so t=2^r b.

If k<=c-2 then r+2<=h, while h>=2c-2>=c+k gives r>=2k. All terms on the right of (1) are divisible by 2^(r+2), which is at least 4A^2.

If k=c-1 then r=h-1 and
    Nt+2a^2 q+aD q^2=2q((N/4)b+a^2+aD q/2).
The bracket is even (its first two summands are odd, its last even). Thus the right side is divisible by 4q>=4A^2, because h>=2c-2=2k.

As S is odd, in both cases J+aD is divisible by a power of two at least 4A^2. The strict bound forces J=-aD. Now Nt=aq(-Dq-2a). The original congruence, not just its rationalization, gives N | 2Da^2 q using the exact identity
    (2aq+D)aq(-Dq-2a)+Na(q-1)=-aS(N+2Da q).
No odd prime divisor of N divides a (N=A^2 mod a) or D (N=4a^2 mod D), so N is a power of two. Since N/4 odd, N=4. The positive norm forces a=1 and A=4 (A=2 forbidden), hence D=0 and Nt=-2q<0, contradiction.

## Boundary k=c: a short exact residue obstruction

Here l=h>c, A=2^c, B=q, and P=q*a+A*b has valuation c. From P=2q(3u-z)-2z and |z|<A, we get z=epsilon*A/2 for epsilon in {-1,1}. Let L=q/A=2^(h-c). The sum and product identities imply
    b=L(6u-epsilon*A-a)-epsilon,
    L[a(6u-epsilon*A-a)-2Au+epsilon*A^2/2]=epsilon*a-u.
Thus u=epsilon*a+L*r0 for an integer r0 and
    F=a(6u-epsilon*A-a)-2Au+epsilon*A^2/2=-r0.         (2)
Since A divisible by 4 and a,u odd, F=1 mod 4; hence r0=3 mod 4.

* h>=2c: L>=A, and 0<u<A/2, 0<a<A give only r0=0 for epsilon=1, or r0=1 (if L=A) for epsilon=-1. Neither is 3 mod 4.
* h=2c-1: L=A/2. For epsilon=1, r0 in {-1,0}, so r0=-1 and u=a-A/2. Substitution in (2) gives 5a^2-6Aa+3A^2/2=1, impossible modulo 8 (left side 5). For epsilon=-1, 0<u+a<3A/2 gives r0 in {1,2}, neither 3 mod 4.
* h=2c-2: L=A/4, and h>=8 implies c>=5 and L divisible by 4. Since u=epsilon*a mod 4, F=5 mod 8 for epsilon=1 and F=1 mod 8 for epsilon=-1. Thus r0=3 or 7 mod 8 respectively. But -A<u-a<A/2 forces -4<r0<2 in the positive case, and 0<u+a<3A/2 forces 0<r0<6 in the negative case. Neither interval contains the required residue.

Thus k=c is impossible as well.

## Large minimum and consequence

The remaining k>=c+1 forces z=0: 2^k divides P and q and hence 2z, while |z|<2^c. Then P=6uq, ab=u(2q-1), u>0. If k<l, v2(P)=k<=h but v2(6uq)>=h+1, contradiction. Thus k=l=(h+c)/2. With j=(h-c)/2, V=2^j, we have j>=2 for h>=8 (parity h=c mod 2), and exactly the earlier equal-split equation and factorization:
    x=(a-b)/2, x^2=9u^2 V^2-u(2q-1),
    u=v*w^2, v squarefree, M=2q-1=v*U*W,
    U+W=6wV, a=v*w*U, b=v*w*W.
The earlier factor reconstruction and inequalities apply without change. In particular if M has only primes 1 mod 3, this entire nonsharp band range is impossible. Write Cmax=floor((h+2)/2). After the earlier sextic exclusion of the sharp pair, all qualifying noninverse reciprocal exponents under both subfield hypotheses have combined complementary binary weight at least 3h+Cmax+3. This improves the previous bound by two.

## New infinite families, and exact finite divisor profiles

For odd exponent e=h+1, write e=3^r*d with gcd(d,3)=1. A prime p=2 mod 3 dividing 2^e-1 has multiplicative order of 2 dividing e and p-1. Since 3 does not divide p-1, that order divides d. Conversely each prime of 2^d-1 divides 2^e-1. Hence the bad primes (2 mod 3) of the two Mersenne numbers are exactly the same. The prime 3 does not divide either because the exponents are odd. Thus every previously certified good odd d yields an infinite family h=3^r*d-1 with the same factor obstruction, not only pure powers of 3. For example d=5,7,13,17,19 are good by their explicit Mersenne prime values; d=25 is good since 2^25-1=31*601*1801, all three primes 1 mod 3. This inheritance statement concerns the factor condition only; the inverse-subfield restrictions are not presumed in unknown degrees. Examples h=80 (degree 480), h=520 (degree 3120), h=728 (degree 4368) give conditional bounds 284, 1824, 2552.

The local two-method direct replay for h=2..28 counted 5,392,645 coordinates and 5,274,978 units, compared against 1,596 divisor-pair tests. Both methods agree, including exactly one nonsharp pair at h=17, c=9 (s,t)=(9204400128,15156117504). This is a necessary chart candidate, not a qualifying differential power. No nonsharp pair occurred in any tested even h. The small dimensions h<8 are finite checks, not included in the stated algebra theorem.

For every even h=8,10,...,128, complete prime factorizations of M and recursive primitive-root certificates were generated and independently checked. The two enumeration methods (three-way distribution of prime powers, and squarefree-divisor then complementary factor-pair enumeration) agree on 68,015 unordered choices, with no retained nonsharp pair in the widened range. All 300 prime certificates were independently verified by exact modular exponentiation and gcd; the primality criterion follows from a certified factorization of p-1 and an element of order exactly p-1 modulo p. No probabilistic primality assumption is needed. Thus the same conditional bound 3h+floor((h+2)/2)+3 holds for these 61 even h, regardless of M's prime residue pattern. Neither this nor any previous conditional chart obstruction proves the registered universal theorem.

No new upstream filing, credit, or claim of Lean acceptance. Existing verified finite results and held exact parent packet remain separate.
