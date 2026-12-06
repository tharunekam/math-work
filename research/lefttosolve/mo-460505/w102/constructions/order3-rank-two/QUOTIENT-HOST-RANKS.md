# Quotient ranks and separation of rank-one host orbits

Conditional on the regular ternary translation model (2187,3,27) with order-three linear Jordan type (3,3,1). This is an independent host-incidence refinement of CHART-NORMAL-FORM.md and CAP-SECTIONS.md, not a reassignment of any signed-construction interval. The registered existence problem is not resolved.

## Rank counts on the fixed quotient

Use coordinates (a,z,j,t), with a,j,t in F3^2 and z in F3. Write H for the fixed three-space, A=H intersect im(g-I), E=ker((g-I)^2), and K=im(g-I)={(a,0,j,0)}. The quotient map pi:V -> F3^3 is pi(a,z,j,t)=(z,t). The induced action of g on this quotient is the identity. K has 40 projective points and contains exactly the q=|Q intersect A| fixed shorts; there are no other shorts in E outside H. No vector host is contained in K, since every host contains four shorts but q<=2.

Let n_r count the 109 vector hosts of quotient rank r in {1,2,3}. Let W_A be the sum of the nonnegative integer short weights w(s)=(d(s)-1)/3 on A. Rank-r hosts have intersection with K of vector dimension 3-r. Counting multiplicity at the 40 projective points of K gives

    n1+n2+n3=109,
    4*n1+n2=40+3*W_A,
    n3=3*(n1+23-W_A).

For any projective quotient point p, let n_r(p) count rank-r hosts whose quotient image contains p, and let W(p) sum the weights of short directions projecting to p. Its normalized projective fiber has 81 points; a rank-r host over p contributes exactly 3^(3-r) points to it, since each normalized quotient vector has that many lifts in the host. All nonshort directions occur once. Thus

    9*n1(p)+3*n2(p)+n3=81+3*W(p).

Every fixed vector host has quotient rank one: H does, and any other fixed host has a single Jordan block of length three on the host (CHART-NORMAL-FORM.md); its restriction of g-I has rank two and is killed by pi. All rank-two and rank-three hosts therefore occur in g-orbits of three. Because g acts trivially on the quotient, n2(p) is divisible by three. For any p off the z-axis every short over p belongs to an orbit of size three with constant weight, so W(p) is divisible by three. Reduction of the last displayed identity modulo nine yields n3 divisible by nine. By the fixed-host count in CHART-NORMAL-FORM.md the total number of fixed hosts is 1 mod 3, hence n1=1 mod 3. The kernel identity now implies W_A=0 mod 3. These conclusions apply to all three quadrangle types.

## The quadrangle-disjoint case q=0 (type XXXX)

Here K has no shorts, so the intersections with K of all rank-one hosts are pairwise disjoint two-dimensional vector subspaces (otherwise they share a nonshort direction). One is A, from H. Every other is complementary to A in K, and is uniquely a graph a=M j of a 2-by-2 matrix over F3. The action of g on K is (a,j)->(a+j,j), hence the corresponding three kernels in a host orbit are M,M+I,M+2I. All distinct kernels are disjoint, so any difference of two matrices belonging to distinct kernels is invertible. In particular no host orbit outside H is fixed, and the cosets M+F3 I of different host orbits must be different. The capacity 4*n1<=40 gives n1=1+3u for 0<=u<=3. Consequently

    (n1,n2,n3)=(1+3u,36-12u,72+9u).

The unique rank-one host whose image is the z-axis is H, because any host over that axis lies in E, and E has no other vector host.

Every matrix coset has exactly one trace-zero representative. Write this as [a,b;c,-a]. Two distinct trace-zero representatives M,N can coexist if and only if every M-N+lambda I is invertible (lambda in F3), equivalent to det(M-N)=1, since det(M-N+lambda I)=det(M-N)+lambda^2. Thus the 27-coset compatibility graph has 81 unordered edges and 27 triangles. Its six neighbor differences are the signed pairs of (0,1,2),(1,1,1),(1,2,2) in (a,b,c) coordinates. These three vectors are a basis, so the graph is the Hamming graph on three ternary coordinates. Every clique of size three is a coordinate line. In the case u=3 the ten kernels form a full spread of K, comprising A and the nine matrices M+lambda I+mu B with det(B)=1, trace(B)=0. This is a translate of the field-multiplication spread because B^2=-I and X^2+1 is irreducible over F3.

## Two rank-one host orbits cannot have the same exterior quotient point

This is a complete finite exclusion in the q=0 case. Fix an exterior quotient point p=(z,t), normalize t to one of (0,1),(1,0),(1,1),(1,2). Its fiber is the affine four-space with coordinates (a,j). A rank-one host with kernel graph M meets the fiber in the nine-point affine plane a=M j+b, with arbitrary b in F3^2. For fixed p its g-image has matrix M+I and intercept b-(M+I)t, by substituting the new j=j_old+t in the action. The value z does not occur. Choosing one trace-zero matrix and one of nine intercepts specifies all three planes of the orbit uniquely.

Any two distinct rank-one hosts in this fiber have complementary kernels and hence intersect in exactly one point of the fiber. Their unique intersection direction must be short; nonshort directions belong to unique hosts. Thus all pairwise intersection points of the six planes of two host orbits must belong to the short cap. Each plane may contain at most four of these points. Moreover in a normalized projective fiber three distinct points are projectively collinear if and only if their affine coordinate sum is zero: their relation coefficients must all be nonzero, and the coefficient sum is zero in the nonzero quotient, forcing all three coefficients equal.

Enumerate all 81 unordered compatible coset pairs and all 9^2 intercept pairs for each of the four t. The following counts are disjoint by giving priority to the host short-count violation:

| t | assignments | a host has >4 forced shorts | forced points collinear | passes both |
|---|---:|---:|---:|---:|
| (0,1) |6561|2187|4374|0|
| (1,0) |6561|2187|4374|0|
| (1,1) |6561|2187|4374|0|
| (1,2) |6561|2187|4374|0|

As a redundant stronger-domain check, all 27 compatible coset triples and 9^3 intercept triples for each t are rejected by host short count alone (19683 per t). Both predicates were checked on all 104976 pair/triple assignments: direct sets of nine physical points per plane, and independently solving each intersection by the explicit inverse of M-N, testing plane membership by its defining equation and enumerating affine triples. The predicates agreed on every assignment; the common domain and orbit generator are shared. The exact verifier, executed to completion in JavaScript, is verify-quotient-rank-one-collisions.mjs at d77ebc32688cbdac0b6abff0282f52924e997b02, blob 028939dfe07427377eaf645e2cd640c698aeedbe, read back byte-for-byte. Execute with Node, no external packages.

Therefore the u exterior rank-one host orbits occupy u distinct quotient points (chart-height layers). For each occupied layer there are at least three short-orbit labels: within the three hosts of its orbit the three pair intersections are distinct, since otherwise the common point is fixed by g but no exterior direction is fixed. Each host has exactly four shorts, two of which are these intersections. The remaining two in each host cannot belong to another of the three hosts. The union of their short sets therefore has exactly nine points (three shared and six unshared), or three g-orbits.

For each exterior quotient point p put L(p)=W(p)/3, the sum of the weights of its selected orbit labels, and B(p)=n2(p)/3. Let e(p) be the indicator that it contains one of the u rank-one orbits. The fiber identity becomes

    L(p)=u-1+3*e(p)+B(p).

Thus all twelve layers have positive weight if u>=2. If u=3 the rank-two count is zero; precisely three distinct layers have weight five and the other nine have weight two, while the four fixed shorts in H have total weight nine (from the z-axis fiber identity). The three distinguished layers each contain at least three exterior orbit labels. In the u=0 case every exterior point lies on at least one rank-two quotient-image line counted with multiplicity B(p). These are constraints on the actual host partition, not merely on the short cap. They may be used without enumerating rank-three graph hosts.

No other quadrangle type is excluded by this pair enumeration: when q>0 the kernel intersections can share fixed short directions and need not be complementary. No Lean-kernel receipt or root submission is asserted.
