# A quadratic separation from locally projective point residues

**Theorem.** In an unrestricted finite balanced Lobachevsky geometry of the registered type, let k>=3 be the line size, m>k^2 the plane size, s=(m-1)/(k-1), and t=(v-k)/(m-k). If the point residues are not projective planes (equivalently t>s), then

    t-s >= k(k-3)+2.

In addition the complete finite classification of possible positive excesses u=t-s through 100 gives the following unconditional lower bounds within the nonprojective branch:

| line size k | necessary excess u |
| --- | ---: |
| 3 | >= 5 |
| 4 | >= 17 |
| 5 | >= 24 |
| 6 | >= 37 |
| 7 | >= 71 |
| 8 | >= 97 |
| >= 9 | >= 101 |

These are necessary conditions only. In particular the k=3, u=5 arithmetic survivor has 273 points and 21-point planes; this is not a constructed witness. No locally projective case is excluded by this theorem.

## Exact incidence setup

Write u=t-s, r=1+(s-1)t, p=rt/s, b=ms/k, v=1+(k-1)r, m=1+(k-1)s. Here r is the number of lines through a point, p the number of planes through a point, and b the number of lines in a plane. The residue at a point is a Steiner 2-(r,s,1) design of replication t, so t>=s. The hyperbolic inequality m>k^2 implies s>=k+2. Let E count the planes through a point exterior to a fixed plane and disjoint from it. The preceding general disjoint-plane theorem (057c5e51f223cdcb259c1a2bff00072b2b2ba98a) gives E>0, and exact counting gives

    E=p-b-mu.

Since sp=rt and r=1+(s-1)t, integrality gives s|t(t-1), or equivalently s|u(u-1).

## The affine residue gap u=1 is impossible

If u=1, then t=s+1, r=s^2, p=s(s+1). Since the total plane count vp/m is integral,

    m | (1+(k-1)s^2)s(s+1).

Modulo m we have (k-1)s=-1 and gcd(s,m)=1, so m|s^2-1. Multiplication by (k-1)^2 now gives m|k(k-2). But 0<k(k-2)<k^2<m, a contradiction.

This excludes affine point residues using only incidence integrality, without invoking their classification. The case u=2 is already impossible since s|2 and s>=5. Thus a nonprojective residue has u>=3 and

    k+2 <= s <= a=u(u-1).

## Analytic quadratic lower bound

For k=3 the stated quadratic bound already follows from the preceding argument. Suppose k>=4. Set K=k(k-3), and assume for contradiction that 3<=u<=K+1. Direct expansion of the exact E formula gives

    E/s = s/k + (u^2-3u+1)/s - (k-3)u - 1 - 1/k - a/s^2.

Set B=u^2-3u+1>0 and F(x)=x/k+B/x on the positive real axis. Since F''(x)=2B/x^3>0, its maximum on [k+2,a] occurs at an endpoint (the interval is nonempty by the necessary divisibility above).

At x=a, use B<a and u-1<=K:

    F(a) < a/k+1 <= (k-3)u+1.

At x=k+2, exact subtraction gives

    F(k+2)-(k-3)u-1-1/k
      = 1/k + [u(u-(k-3)(k+2)-3)+1]/(k+2)
      <= 1/k + [1-2(k-2)u]/(k+2) < 0.

The last inequality holds for k>=4 and u>=3: 2(k-2)u>=12 while (k+2)/k<=3/2. Thus both endpoints have F(x)<(k-3)u+1+1/k. Convexity and the expression for E/s imply E<0, contradicting positivity. Therefore u>=K+2. The proof has no bound on any of the parameters.

## Complete arithmetic census for 2<=u<=100

For each fixed u, s is a positive divisor of u(u-1), and k ranges from 3 through s-2. Consequently the search is finite even without an ambient-size or line-size bound. Necessary integrality tests are

    k | ms,  k | vr,  m | vp.

The condition s|u(u-1) guarantees p is integral. Filter the remaining rows by E>0. A direct Python loop over s and u, and a separate divisor-first BigInt JavaScript loop over u,s,k, compute the same 237 surviving parameter triples. No line size outside 3 through 8 occurs. The earlier lower bound E>=min(s+1,2k-1) and residue-sensitive first/second moments do not remove additional rows in this interval; this is explicitly checked rather than assumed.

| k | least u in the necessary-condition census | s | t | m | v | E |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 5 | 10 | 15 | 21 | 273 | 29 |
| 4 | 17 | 8 | 25 | 25 | 529 | 75 |
| 5 | 24 | 276 | 300 | 1105 | 330005 | 2159 |
| 6 | 37 | 9 | 46 | 46 | 1846 | 115 |
| 7 | 71 | 14 | 85 | 85 | 6637 | 510 |
| 8 | 97 | 16 | 113 | 113 | 11873 | 791 |

Together with the exact exclusion u=1, this proves the displayed finite-range lower bounds. The analytical quadratic bound is stronger than the finite census for sufficiently large k and applies for every k. The remaining parameter rows have only survived necessary arithmetic tests; no plane design or root theorem is asserted. These deductions have not been compiled in Lean.
