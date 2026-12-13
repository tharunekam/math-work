# Cubic support compression at the two nearest-square orders (G26)

## Statement and scope

Let G be a finite simple C4-free graph, minimum degree d, adjacency A,
leave L (off-diagonal pairs with no common neighbor), and degrees g_v.
Put N=d^2+floor(d/2)+eta, eta in {0,1}. Let B_*^2=D-1+max ell_v,
where D=max g_v and ell_v is the leave degree. For a monic integral
cubic f(X)=X^3+aX^2+bX+c with all roots of absolute value <= B_*, let r
be the total nonprincipal adjacency eigenvalue multiplicity not killed
by f. We prove:

**There exist constants epsilon>0 and d0 such that for both bands and
all d>=d0 that are even or nonsquare, r >= epsilon sqrt(d).**

This is a new obstruction for arbitrary actual graphs, not a fixed
leave template. For regular graphs G25 already obtained the stronger
Omega(d) result, so the advance is the irregular case. In particular,
for nonsquare (or even) degrees, an irregular witness with at most six
distinct eigenvalues must have a quadratic principal irreducible factor;
principal factor degree >=3 is impossible. The quadratic principal
factor plus quartic nonprincipal annihilator (six eigenvalues) remains
unresolved. We do not establish a uniform exclusion for arbitrary
spectra, higher fixed offsets, or Erdos 552(ii).

More generally for all d, along any hypothetical sequence with
r=o(sqrt(d)), necessarily d is eventually odd square, alpha=mean(g-d)
tends to 1/2, (1/2+o(1))N vertices have degree d+1 and leave degree zero,
and f=(X+a)(X^2-d) with a an even nonpositive integer. All but o(N)
minimum-degree vertices have triangle-edge degree d+a-1. The surviving
odd-square statement is a necessary condition, not a construction.

This uses G25's cubic-annihilator Perron estimates in
cubic_annihilator_gap.md. It does not assume the G26 rank-two unimodular
anchor, any leave component structure, or a sign restriction on the
residual spectral sectors. The W103 rounded-cut reduction and G16
private-pair/leave-zero results retain their original attribution.

## 1. Exact finite column-support compression

This part applies outside the Ramsey orders as well. Assume all original
degrees >=d, and let H be any set of vertices of original degree d+1.
Write u_v=g_v-d, K=d+a-1, and form the integer symmetric residual matrix

    R = f(A) - K J - u 1^T - 1 u^T.

Put k=rank_Q(R). For i != v and v in H the exact identities
A^2=J+diag(g-1)-L and A^3=AJ+A diag(g-1)-AL give

    R_iv = (d+b) A_iv - (AL)_iv - a L_iv.                  (1)

Let H_C be any subset of H with 1<=ell_v<=C. Select I contained in H_C
whose columns of R span the columns indexed by H_C; |I|<=k (including
the zero-rank case). Define

    S = union_{v in I} ({v} union L(v)),
    U = S union N_G(S).

Then |S|<=k(C+1). By (1), each selected column has support in U:
A_iv contributes in N_G(v), L_iv in L(v), and (AL)_iv in N_G(L(v));
the diagonal contributes only v. Every H_C column therefore vanishes
outside U by linearity.

Fix v in H_C and w in L(v). For x in N_G(w) outside {v} union L(v),
we have x not adjacent to v, since v,w have no common neighbor. Hence
(1) gives R_xv=-(AL)_xv<=-1, so x lies in U. Thus at least
    g_w-ell_v >= d-C
neighbors of w lie in U (the excluded set {v} union L(v) contains w
itself, which is not adjacent to w). If w is outside S, at most |S|
neighbors of w are in S and at most |S| neighbors of w can be adjacent
to some z in S: for each z distinct from w, there is at most one common
neighbor. Consequently |N_G(w) intersect U|<=2|S|.

It follows that if d > C+2k(C+1), all the leave neighbors of H_C lie
in S. Since L is symmetric and each H_C row is nonempty, the exact
packing bound is

    |H_C| <= |S| max ell <= k(C+1) max ell.                (2)

Equivalently every such graph satisfies at least one of the two finite
alternatives d<=C+2k(C+1) or (2). This conclusion uses the actual
zero-codegree property of G; arbitrary PSD or rounded-cut-compatible
prescribed leaves need not satisfy the column identity and transport.

Another finite estimate is the following column energy. For v in H,
each w in L(v) has at least g_w-ell_v>=d-ell_v neighbors outside
{v} union L(v), none adjacent to v. The sum of (AL)_iv over i distinct
from v and outside A(v) and L(v) is therefore >=ell_v(d-ell_v).
These entries of R equal -(AL)_iv and are integers. Thus

    sum_i R_iv^2 >= ell_v(d-ell_v).                       (3)

For ell_v>d the right side is negative and the inequality is harmless.

There is also a useful exact zero-leave consequence. For Z={v in H:
ell_v=0}, every such v has all incident edges in triangles. The columns
are

    R e_v = (d+b) A e_v + (ad+c) e_v.                    (4)

If |Z|>k and d+1>2k, then b=-d and c=-ad. Indeed choose a column basis
I0 contained in Z, |I0|<=k, so the support of all Z columns lies in
I0 union N_G(I0). If d+b !=0, for v in Z outside I0 the support contains
all d+1 neighbors of v, contradicting the same common-neighbor bound.
After b=-d, the columns in (4) are scalar coordinate vectors. If ad+c
is nonzero, |Z| of them are linearly independent, contradicting k<|Z|.

## 2. Ramsey-scale small-rank contradiction

Suppose there is an unbounded sequence with r=o(sqrt(d)). We use the
previous G25 estimates, uniformly for eta=0,1 (the proof there works
for both): g_v in {d,d+1} for large d by the minimum-degree capacity,
max ell=O(d), B_*=O(sqrt(d)), and the simple principal eigenvalue
lambda>=d. In particular, r<=d eventually. Writing alpha=mean u,
F=f(A), gamma=f(lambda)/N, and P for the principal projector, G25 gives

    gamma-2alpha = d+a-3/2+alpha+O(d^(-1/2)),
    dist(alpha-1/2,Z) = O(sqrt((r+1)/d)),
    ||f(lambda)P - ((gamma-2alpha)J+u1^T+1u^T)||_F
         = O(N/sqrt(d)),
    ||F-f(lambda)P||_F <= sqrt(r) (2 B_*)^3.

Since 0<=alpha<=1, alpha=1/2+O(sqrt((r+1)/d)); thus each degree class
has (1/2+o(1))N vertices. With K=d+a-1 the residual R of section 1
satisfies

    k<=r+3,
    ||R||_F=O(sqrt(r+1) d^(3/2)).                        (5)

Here the subtracted matrix KJ+u1^T+1u^T has rank <=2. All constants
are absolute at the two nearest bands.

For a high vertex (g=d+1) the leave row identity gives
ell_v<=N-1-(d+1)(d-1)=floor(d/2)+eta. Thus d-ell_v>=d/2-1.
Summing (3) over H and using (5) yields

    sum_{v in H} ell_v = O((r+1)d^2).                    (6)

Take C=floor(sqrt(d)). By (6), only O((r+1)d^2/C)=o(N) high vertices
have ell>C. Since k(C+1)=o(d), the strict threshold of (2) holds
for all sufficiently large d. Thus the high vertices with 1<=ell<=C
number at most k(C+1) max ell=o(N). Consequently

    |Z|=(1/2+o(1))N.                                    (7)

The set Z is nonempty. Its vertices have degree d+1 and all incident
edges in triangles. In a C4-free graph the neighborhood of a vertex
induces a matching; hence d+1 is even and d is odd. This already rules
out every even-degree small-rank sequence (including even squares).

Moreover (7) implies |Z|>k and d+1>2k. By (4) we have b=-d,c=-ad,
so f=(X+a)(X^2-d) exactly, with no reliance on any anchor inertia.

Because R is symmetric of rank <=k, its nuclear norm is bounded by
sqrt(k)||R||_F. The sum of the absolute diagonal entries is at most
its nuclear norm (expand in orthonormal eigenvectors and take absolute
values). From (5),

    sum_v |R_vv|=O((r+1)d^(3/2))=o(N).                   (8)

The diagonal entries are integers, so all but o(N) are zero. For a
low vertex (g=d), R_vv=q_v+ad+c-K=q_v-d-a+1, where q_v=(A^3)_vv
is the even number of incident triangle edges. Thus for almost all low
vertices q_v=d+a-1. As d is odd and q_v even and <=d, it follows that
a is even and a<=0. (This conclusion only requires one such low vertex.)

Finally suppose d is nonsquare. The roots +sqrt(d),-sqrt(d) are
conjugate under Q and have equal adjacency multiplicities, as A has
integral characteristic polynomial. They are both killed by f and
neither is the principal eigenvalue for large d. The other possible
f-root -a is nonnegative. The total trace contributed by lambda and
by the r nonprincipal eigenvalues not killed by f is at least
lambda-r B_* >= d-O(r sqrt(d))=d-o(d)>0.
All other eigenvalues together have nonnegative trace. This contradicts
tr A=0. (No irrational-root cancellation assertion is made for odd
square d.)

The contradiction rules out any unbounded sequence with r/sqrt(d)->0
and degrees even or nonsquare. By the negation of the quantified
Omega bound, this proves the stated existence of epsilon,d0 uniformly
for both nearest bands. No explicit numerical epsilon or d0 extracted.

## 3. Distinct-eigenvalue consequence

For an irregular nearest-band graph, d<lambda<d+1 and lambda is an
irrational algebraic integer. Its irreducible rational factor has
multiplicity one because lambda is simple. Suppose there are at most
six distinct adjacency eigenvalues and that factor has degree at
least three. The product of the remaining distinct irreducible factors
has degree at most three and is monic integral (Galois invariance and
integrality of the characteristic polynomial). Pad by powers of X to
obtain a monic integral cubic; all its roots satisfy the nonprincipal
bound B_*. Its residual multiplicity is at most five (the other
conjugates of lambda, each simple). This contradicts the Omega(sqrt(d))
theorem when d is even or nonsquare and sufficiently large. Therefore
only principal factor degree two can survive among irregular witnesses
with at most six distinct eigenvalues in those degrees. In the odd
square case the additional necessary conditions in section 2 still
apply when r is bounded.

## Verification limits

The support/energy lemma and arithmetic have exact computational tests
on genuine finite C4-free graphs, including strict leave-support
controls constructed from edge-deleted polarity graphs. The audit does
not establish the existence of a large nearest-band witness. The
asymptotic spectral extraction uses previous mathematical estimates;
any Lean declarations accompanying this note formalize the listed
finite components, not the complete graph theorem or canonical prize
statement. Comprehensive external novelty has not been established.
