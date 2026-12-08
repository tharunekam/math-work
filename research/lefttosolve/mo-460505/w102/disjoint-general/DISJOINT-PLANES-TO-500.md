# A finite line-size bound for disjoint planes, with no bound on plane size

**Theorem.** In every finite balanced Lobachevsky linear space of the registered type whose line cardinality k satisfies 5 <= k <= 500, each exterior point of each plane lies on another plane disjoint from that plane. No translation symmetry, representability, or restriction on the number of points is assumed. Together with the existing DisjointTriplePlanes.md and DisjointFourPlanes.md this covers all line cardinalities from 3 through 500. This is a necessary property, not a solution to the existential problem.

## Incidence reduction

Write n+1=s=(m-1)/(k-1), where m is the plane cardinality, and t=(v-k)/(m-k), the number of planes through a line. The Lobachevsky condition gives s>=k+2, thus n>=k+1 and m=(k-1)n+k. A point residue is the linear space of directions through the point with lines the pencils of its planes. It has r=1+nt points, lines of size s and degree t. A direction outside a residue line has s distinct joins to it, giving t>=s. The residue has r*t/s lines. Projection of a plane P from an exterior point O is injective on P, and every residue line meets that image in 0,1,k points. Each line of P gives a distinct k-intersection, and the other residue lines incident to an image point meet the image just at that point. Thus the uniform number E of planes through O disjoint from P is
     
    E = t(1+nt)/(n+1) - m(n+1)/k - m(t-n-1).

This is the same incidence identity used in DisjointFourPlanes.md, ultimately from Durante, Lo Re and Olanda (Discrete Mathematics 301 (2005), 66-73, doi:10.1016/J.DISC.2004.11.017). Here we exploit its integer roots uniformly for fixed k.

Suppose E=0. Because E is uniform, all pairs of planes intersect: otherwise choose O on one of two disjoint planes. There exists a line disjoint from P, since the r directions through O include exactly m directions meeting P, and r>=1+n(n+1)>m for n>=k+1. The t planes through this disjoint line partition P by their nonempty intersections, so t<=m. This bound is used only under E=0.

Clearing the denominator of E gives

    k n t^2 + k(1-m(n+1))t + (k-1)m(n+1)^2 = 0.   (1)

Reduction modulo n shows n divides k(k-1)(t-1). Set
     
    C=k(k-1), h=(k-1)^2, d=k h, j=C(t-1)/n,
    N=k+1.

The preceding bounds imply the exact finite integer range

    C <= j <= floor(d(k+2)/(k+1)).

Substitute t=1+n j/C into (1) and multiply by k(k-1)^2/n. Expansion gives

    j^2 n^2 - d(j-h)(n+1)^2 + j C n = 0.

Write A=d(j-h), B=2A-jC, D=j^2-A. Since j>=C, A>0 and B/(jC)=2(k-1)(1-h/j)-1 >= 2(k-1)/k-1>0. Hence

    D n^2 = B n + A

forces D>0. Dividing by n^2 and using n>=N gives D N^2 <= B N + A, equivalently

    N^2 j^2 + (-d(N+1)^2+CN)j + d h (N+1)^2 <= 0.

These two quadratic inequalities in j and the finite integer range above are the complete necessary search domain. Every solution of (1) in the geometry must make the positive integer

    Delta=B^2+4 D A = (2 D n-B)^2

a perfect square. Neither search caps n or t. In fact the checked domain has no square Delta at all.

## Two independent computations

The Python replay determines integer intervals from the quadratic formula, using integer square roots; it sieves by the square residues of Delta/(k-1)^2 modulo 64,9,5,7,11,13. The identity used by that sieve is

    Delta/(k-1)^2 = k j (4j^2 + (-8k^2+13k-4)j + 4k(k-1)^3).

If Delta is square, its square root is divisible by k-1, so this is a sound necessary filter. CRT extension enumerates all admissible residues for the first four moduli, then the remaining two are checked. All survivors are tested with exact Python integers.

The independent C++17 replay finds the quadratic integer intervals by monotone bisection around the discrete minimum, without using the quadratic formula or any modular sieve. It directly checks every Delta using signed 128-bit integer arithmetic; its floating initial square-root estimate is corrected by exact integer comparisons. For k<=500 the domain has j<500^3, A,D<500^6, B<2*500^6, so Delta<8*500^12<2^127. All operations used in checking the discriminant fit. Both replays exhaust every admissible j for 5<=k<=500.

    k up to    admissible j    square Delta
    100            647170          0
    200           5254370          0
    300          17821570          0
    400          42348770          0
    500          82835970          0

Python independently tested 10,067,940 modular survivors with exact isqrt and returned no square. C++ tested all 82,835,970 discriminants and returned no square. Thus E=0 is impossible throughout the stated line-size range, irrespective of n. In particular any such witness has disjoint planes through every exterior point.

The source and command receipts accompany this note. The older k=3,4 arguments are separate; the present new theorem does not use any claimed completion of the root. No Lean kernel check is asserted for this new result, and no existing construction lane or ownership reservation is changed.
