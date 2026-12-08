# Disjoint planes for every line cardinality: removing the arithmetic cutoff

**Theorem.** In every finite balanced Lobachevsky linear space of the registered type, every point outside any plane belongs to a plane disjoint from that plane. This imposes no restriction on line size, plane size, ambient size, symmetry, or representability. It is a necessary property, not a resolution of MO 460505.

The reduction in DISJOINT-PLANES-TO-100000.md (195c04e4b54ab33107f95633367ea9467fb151da) and DISJOINT-PLANES-PRIME-POWERS.md (60f6b48ad337149d22ba0d62bd86e1f2a2bd734c) applies to an assumed counterexample E=0. Those notes already handle 3<=k<=6, and k=2 cannot satisfy k^2<m because a triangle then closes on three points. For k>=7 the reduction supplies integers n,w, with

    C=k(k-1), h=(k-1)^2,
    A'=C(h-w), B'=C(2h-k)-(2C-k)w,
    D'=C(k-1-w)+w^2,
    D'n^2=B'n+A', 0<A'<B', D'>0,
    B'/D' < n < B'/D'+1,
    0<=w<=k, k|w(w-1), n == w-1 (mod k), C|nw.

The three exceptional values w=0,1,k were excluded analytically in the prime-power note, without assuming that k is a prime power. It remains only to treat 2<=w<=k-1.

## A second integral quantity

Set s=k-w. Then 1<=s<=k-2 and k|s(s+1). Since k>=7, necessarily s>=3. Write q=s(s+1)/k, a positive integer. Define

    e=(n+s+1)/k - nw/C
     =(s+1)/k+(s-1)n/C.

The first expression shows e is integral, by the two congruences in the preceding reduction. The second expression locates it. In fact

    (s-1) B' > C D',
    (s-1)(B'+D') < 2 C D'.

For the first inequality put u=s-3>=0. Direct expansion yields

    (s-1)B'-CD'
      = k^4-7k^3+15k^2-13k
        +u(k^4-5k^3+11k^2-11k)
        +u^2(k^2-2k).

The constant is k^3(k-7)+k(15k-13)>0, the linear coefficient is k^3(k-5)+11k(k-1)>0 and the quadratic coefficient is positive. For the second inequality, use w=k-s to expand

    2CD'-(s-1)(B'+D')
      = 2k^4-5k^3+4k^2-k+w^3+w^2(k+1)
        +k^2 w(k-w)-4k^2w+3kw
      > 2k^4-9k^3+4k^2-k > 0.

Here 0<w<k and all the omitted terms are nonnegative. Combining the two bounds with the strict interval for n gives

    1 < (s-1)n/C < 2.

Since 0<(s+1)/k<1, it follows that 1<e<3. Integrality forces e=2.

## The last contradiction

Define

    T=(s-1)B'+(s+1-2k)(k-1)D'.

The equation e=2 means (s-1)n=(2k-s-1)(k-1). Consequently the strict root interval implies

    T < 0 < T+(s-1)D'.                                    (2)

But using s^2+s=kq, direct polynomial expansion gives

    T = k[R3+(q-3)Q],
    R3 = k^2-3k+w k(k-6)+2w+1,
    Q = k^3-4k^2+ks+2k-s.

All terms in R3 and Q are positive after grouping k^2-3k, k^3-4k^2, and ks-s. Thus if q>=3, T>0, contradicting (2).

For q<=2 use instead the exact identity

    T+(s-1)D' = R2+(q-2)Q2,
    R2 = -2k^3+20k+6+(s-3)(-k^3+3k^2+8k+2),
    Q2 = k(k^3-3k^2+ks-k-2).

For k>=7, -2k^3+20k+6<0 and -k^3+3k^2+8k+2<0 (since k-3>=4 and 4k^2>8k+2). Also Q2>0, since k^2(k-3)>k+2. Therefore T+(s-1)D'<0, contradicting (2). This exhausts every positive integer q, and hence all remaining composite line cardinalities.

Together with the predecessor reductions, E=0 is impossible for every k. This closes the previous numerical cutoff analytically. The new proof uses no finite scan for unbounded k. An independent symbolic polynomial check verifies the four displayed expansions (the last two modulo s^2+s-kq). The small k cases are also directly replayable using the earlier discriminant condition. No Lean checker receipt for this theorem is claimed. The registered existence question and the independently owned constructive reservations remain open.
