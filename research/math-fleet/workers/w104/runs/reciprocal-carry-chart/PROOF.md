# Exact reciprocal complementary-weight gap on the quadratic/cubic inverse chart

Ordinary arithmetic proof extending the previous W104/W23 quadratic-complement-chart and carry-comb theorems. This is a necessary sieve for differential uniformity, not the unrestricted upper bound.

Let h>=2, q=2^h, Q=q^3, M=Q^2-1. Suppose an ambient unit exponent is an inverse rotation on the degree-2h and degree-3h subfields. The compatible rotations have a unique common normalization modulo 6h. Put T=q+1, S=q^2-q+1, L=(Q-1)T. The normalized exponent has d=L*s-1, 1<=s<=S. The chart member s=S is inversion. For every other unit, its compositional inverse is d'=L*t-1 with 1<=t<S and

    2*T*s*t+s+t = 0 mod S.

Indeed d*d'-1=L*(L*s*t-s-t); L=-2T mod S because Q=-1 mod S. The unit test is gcd(2Ts+1,S)=1, and t=-s*(2Ts+1)^(-1) mod S. Inversion is an involution of the noninverse units.

Set k=2h-v2(s), l=2h-v2(t), A=2^k, B=2^l, s=q^2*a/A, t=q^2*b/B, with positive odd a<A, b<B and k,l>=1. The exact complement weights from the preceding chart theorem are h+1+k and h+1+l.

**Theorem.** Every noninverse reciprocal pair in this chart satisfies k+l>=h+2, equivalently the sum of its complementary binary weights is at least 3h+4. The arithmetic bound is sharp for every h>=2. It remains a necessary bound under every additional compatible inverse restriction.

Proof: multiply the reciprocal congruence by AB and use q^2=q-1, q^3=-1, q^4=-q modulo S. With R=AB, P=B*a+A*b, C=P-4ab, E0=2ab-P, obtain

    q*C+E0 = 0 mod S.

Suppose k+l<=h+1, hence R<=2q. On the closed rectangle 1<=a<=A-1, 1<=b<=B-1, a bilinear expression attains both extrema at corners. Direct corner evaluation gives -2R+8<=C<=R-4, -R<E0<=2-A-B<0. For example the mixed-corner C values are R-3B-A+4 and R-3A-B+4, and the high-high value is -2R+3(A+B)-4. All inequalities follow from A,B>=2. In particular

    -4S < -4q^2+6q < q*C+E0 < 2q^2-4q < 2S.

Both C and E0 are even, S odd, so q*C+E0 is either 0 or -2S. For A=B=2 the expression is -2 and neither is possible. Otherwise A+B>=6 and E0<-2, while E0>-2q. If q*C+E0=0, C even implies C<=0 or C>=2; the first gives a negative expression, the second positive. If q*C+E0=-2S, rearrange q*(C+2q-2)+E0=-2. The new coefficient is even, so the two alternatives again give respectively a value below -2 or above zero. Contradiction.

For sharpness take s=q^2/2. Then 2Ts+1=q-1 mod S, a unit because S=q(q-1)+1. Its inverse chart coordinate is t=(S-1)/2=q(q-1)/2 (since q(q-1)=-1 mod S). Thus k=1, l=h+1 and equality holds. This is an arithmetic unit pair, not a new four-uniform family.

## Exact low joint bands in concrete dimensions

For an additional odd factor F dividing S, use T'=(q+1)F, S'=S/F and L'=(Q-1)T'. The same inverse rule holds with T',S'. As the original chart coordinate is F*s and F is odd, all complement weights and k,l are unchanged. The exact arithmetic minimum can be found without enumerating the full chart: enumerate k in increasing order, s=2^(2h-k)*a for positive odd a with s<S', test the unit condition, compute the full inverse coordinate t, and keep the least k+l found. Once 2k exceeds the incumbent minimum, no untested unordered reciprocal pair can match or improve it: its smaller k would have been tested earlier. A pair deliberately removed must be removed in both orientations. This is an exact exhaustive branch bound, not a heuristic.

- h=2..30, F=1: the sharp pair above is the unique unordered minimizer in each of the 29 exact arithmetic profiles. This uniqueness is a finite computation, not asserted universally.
- Degree 96, h=16, F=1: the original minimal pair has complement sum 52. The prior quadratic-complement-chart explicitly identifies its unique weight-18 member as excluded by the earlier complete dyadic classification (84ee5771); inversion preserves differential uniformity. Remove only that reciprocal pair. The exact remaining unit-chart minimum is 64, uniquely attained at chart coordinates 2853738624 and 4160749568, with complement weights 42 and 22 (k=25 and 5). Therefore every putative noninverse four-uniform orbit in degree 96 has one orientation with at least 32 zero bits. This applies to reciprocal pairs and is stronger than the previous individual minimum, but is not a full exclusion.
- Degree 120, h=20: the known degree-24 inverse restriction in addition to degree 40 and degree 60 forces F=241. The exact remaining noninverse unit-chart minimum is 83, uniquely attained at coordinates 1817919488 and 2919235584, with complement weights 47 and 36 (k=26 and 15). At least one of a putative reciprocal pair thus has at least 42 zero bits. No claim that the minimizer is four-uniform.

The independent audit computes original d and inverse d' modulo M (not just inverse coordinates), verifies both binary complement weights directly, and checks the exact branch bound. 31 exact profiles, 233688 chart candidates, 228693 unit checks; a separate BigInt replay uses extended Euclid modulo S' and verifies all minima and minimizer sets. The degree-96 removal relies explicitly on prior ordinary dyadic exclusion, not a new kernel verification. No standalone registered filing exists for this necessary arithmetic lemma; canonical parent mismatch and ownership gates remain unchanged. Full proof is ordinary; the Lean helper is staged separately and not yet checked.
