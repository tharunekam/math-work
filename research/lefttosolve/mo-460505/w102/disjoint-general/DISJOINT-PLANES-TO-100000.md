# Disjoint planes for line sizes through 100,000: divisor reduction

This extends DISJOINT-PLANES-TO-500.md (c95c05aed88c72172dd5580b7aec4a6eacf4fbf2). It concerns the unrestricted incidence model, not a special translation construction.

**Theorem.** In a finite balanced Lobachevsky linear space of the registered type with 3 <= k <= 100000 points per line, every point outside a plane lies on a plane disjoint from that plane. There is no bound on the cardinality of a plane or of the ambient point set. This does not settle existence.

## General reduction

Use the predecessor's notation: s=n+1=(m-1)/(k-1), m=(k-1)n+k, t=(v-k)/(m-k), n>=k+1 and t>=s. The number E of planes through any exterior point disjoint from a given plane is uniform and is

    E=t(1+nt)/(n+1)-m(n+1)/k-m(t-n-1).

Assume E=0. All distinct planes meet in one point or a line (their intersection is closed and cannot contain a noncollinear triple). A line disjoint from a fixed plane P exists: through an exterior point there are 1+nt>m lines, exactly m of which meet P. The planes through this line partition P into nonempty intersections of size 1 or k. Consequently t<=m and t==1 mod (k-1). In fact t<m: at t=m the displayed formula equals m(k-1)(s-k)/k>0. Similarly t=s gives E=n(s/k-1)>0.

Put C=k(k-1), h=(k-1)^2, d=k h and j=C(t-1)/n. The predecessor establishes j integral, C<=j<=d(k+2)/(k+1), and

    A=d(j-h), B=2A-jC, D=j^2-A,
    D n^2=B n+A,  A,B,D>0.

These identities also follow directly by clearing E's denominator and reducing modulo n.

For k>=7, D(C+2)=-d+4C+4<0. D is a convex quadratic symmetric about d/2. Therefore j must be C, C+1, or j>=j0=d-C-1. The first case means t=s, already impossible. In the second case A=C^2, B=C(C-1), D=2C+1. Since t is integral, C divides n; but the polynomial D n^2-B n-A has a unique positive root strictly below C (its value at C is C^2(C+1)>0). This is impossible.

Only the upper branch j>=j0 remains. In that branch B>A: indeed A-jC=(d-C)j-dh>0 using C<=d/6, j>=3d/4 and h<=d/7. For every solution the positive root satisfies

    B/D < n = B/D+A/(D n) < B/D+A/B < B/D+1.

Thus there is at most one possible integer n, namely floor(B/D)+1; the strict upper inequality also handles integral B/D (then there is no integer root).

## A finite divisor search with at most six candidates per divisor

Write t=1+(k-1)u and reduce u/n=b/a to coprime positive integers. Because j=d b/a is integral, a divides d. Write n=a z for positive integral z. In particular N=max(k+1,a)<=n.

Since j<=9d/8 and N>=8, A<=9d^2/8, B<=9d^2/4. Hence

    D <= (B+A/N)/N < (5/2)d^2/N.

Also D(j0)>0 and D(j)-D(j0)=(j-j0)(j+j0-d), where j+j0-d>=d-2C-2>d/2. Hence

    0<=j-j0<5d/N.

For each divisor a of d, let step=d/a. Every possible b lies from ceil(j0/step) to floor(j0/step)+5 inclusive. There are at most six values, regardless of k. Test gcd(a,b)=1, the upper j bound, D>0 and D<=floor((B+floor(A/N))/N). Set n=floor(B/D)+1, test n>=N, a|n, and finally A%n=0 and D*n=B+A/n. These operations suffice to disprove E=0 if none pass.

divisor_scan.cpp implements this enumeration using exact signed 128-bit arithmetic. The tested cutoff is 100000. Even the code's allowed cutoff of 1000000 has d<10^18, every candidate j<6d, and all products in the program fit signed 128-bit (D*n is at most B+D); in particular no discriminant or squared candidate n is formed. Positive denominators are checked by construction and the B>A assertion.

## Independent reduced-equation replay

There is a stronger universal denominator bound. Since t<m and t==1 mod (k-1), u<=n, so b<=a. Put c=a-b>=0, q=a^2-kbc. In the equation D n^2=B n+A substitute j=d b/a and n=a z, divide by d h, then multiply by k-1. The result is

    (k-1) q z^2 = [k(2k-3)b-2(k-1)a]z + C*b/a-(k-1).

Every term except C*b/a is an integer. Coprimality gives **a|C**, a genuine stronger necessary condition for every k>=7. Also q>0. If c=0, coprimality implies a=b=1. Otherwise j>=j0 gives c<=a/(k-1)+a/d. Since a<=C, this implies c<=floor(a/(k-1)): if a<C the additional term is strictly less than 1/(k-1), and if a=C the first term is already integral. The strict j-j0 bound gives c>a/(k-1)-5. It is therefore enough to examine c between max(1,floor(a/(k-1))-5) and floor(a/(k-1)), plus the isolated a=1,c=0 case.

The second verifier reduced_scan.cpp enumerates the divisors of C by combining the divisors of coprime k,k-1, then enumerates the c interval rather than the original j interval. It works directly with the reduced equation L z^2=P z+R. In the necessary upper branch L,P,R are positive. It searches the entire integer interval 1<=z<=(P+R)/L by bisection, not the first verifier's one-integer root approximation. The exact monotone comparison is L*z<=P+floor(R/z), and the root check also requires R%z==0. It checks a*z>=k+1. The code intentionally searches a superset of the necessary reduced cases. The bound L*z<=P+R+L at the upper endpoint ensures all computed products fit 128-bit for the stated cutoff.

## Results

The first independently executed census covers k=7,...,100000: 39,126,852 denominator visits, 195,734,254 candidate ratios, 80,840,526 coprime ratios and 25,130,097 in its exact necessary domain. Only 99,994 pass the preliminary integral-n filter; none satisfy the final equation.

The reduced-equation implementation examines 24,907,949 pairs (a,c), of which 11,610,085 are coprime and have positive reduced coefficients. It finds zero roots. Both implementations thus exclude E=0 for every k=7,...,100000; the predecessor covers k=3,...,500, including 3 through 6. Full logs, source hashes and replay commands are recorded separately.

This is a general finite arithmetic obstruction, not a Lean kernel receipt or complete proof of the registered existential statement. The result makes no assertion about k>100000. The active construction reservations are unchanged.
