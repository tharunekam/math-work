# Irregular five-eigenvalue obstruction at both nearest-square bands (G26)

## Statement and scope

For all sufficiently large d, a simple irregular C4-free graph G of
minimum degree d and order N=d^2+floor(d/2)+eta, eta=0 or 1, has at least
six distinct adjacency eigenvalues. There is no triangle-density or
degree-parity assumption. Combined with the G25 regular theorem in
quartic_spectral_multiplicity.md, this covers the entire minimum-degree
five-eigenvalue family at these two bands. It does NOT prove universal
nonexistence, any higher fixed-offset theorem, or Erdős 552(ii).

We use the G25 estimates proved in cubic_annihilator_gap.md, including its
irregular Perron correction, integer cubic distance bound and small-rank
quadratic obstruction. The square identity/commutator and rounded cuts
are earlier W18/W103 work; the G16 zero-leave and private-pair work is
not being rederived as a discovery. The new argument is a unimodular
rank-two anchor, an O(sqrt(d)) exceptional set, and exact clean-neighborhood
transport, followed by a trace contradiction.

## 1. Reduction to an integral cubic of rank exactly two

Argue by contradiction along unbounded d. Use A for adjacency, L for
the zero-codegree off-diagonal leave, g_v for degrees, u_v=g_v-d,
alpha=mean(u), and lambda for the positive Perron eigenvalue. Since
D(d-1)<=N-1, D<=d+1 for large d. Irregularity gives both degree classes,
0/1 surplus. The previous A^2=J+diag(g-1)-L bound implies connectedness,
a simple principal eigenvalue, all nonprincipal eigenvalues of absolute
value O(sqrt(d)), and d<lambda<d+1. Thus lambda is irrational (it is an
algebraic integer).

Its complete irreducible rational factor has multiplicity one. If its
degree is >=3, or if there are fewer than five distinct eigenvalues,
the product of the remaining distinct factors has degree <=2. Padding
by X if necessary, this is an integral quadratic missing at most four
nonprincipal eigenvalues, contrary to the G25 quadratic rank obstruction.
Consequently the principal factor has degree two, with conjugate lambda',
and the other three distinct eigenvalues have a monic integral cubic
f(X)=X^3+aX^2+bX+c annihilator. F=f(A) has rank exactly two, supported on
the two principal conjugate eigenspaces, and a=O(sqrt(d)).
f(lambda)=(1+o(1))d^3>0 and |f(lambda')|=O(d^(3/2)).
The G25 cubic distance bound with residual multiplicity r=1 implies
alpha=1/2+O(d^(-1/2)); both degree classes have size (1/2+o(1))N.

## 2. Exact unimodular anchor from the Perron correction

Let v be the positive Perron vector normalized to mean one. The prior
estimates give uniformly v_i=1+O(1/d), and
||v-1-(u-alpha*1)/d||_2=O(sqrt(N)/d^(3/2)).
Write gamma=f(lambda)/N. The earlier trace elimination gives
gamma-2alpha=d+a-3/2+alpha+O(d^(-1/2)).
Set K=d+a-1, an integer. The principal projector expansion and the
rank-one conjugate residual imply
||F-(K J+u 1^T+1 u^T)||_F=o(N).
Also the sum of absolute diagonal errors is o(N): on the principal
projector this follows by expanding v_i^2 using its uniform bound
and Cauchy-Schwarz on the above L2 correction, and on the secondary
eigenspace the sum is exactly |f(lambda')|=o(N). Thus all but o(N)
diagonal entries agree with K+2u_i, and all but o(N^2) entries agree
with K+u_i+u_j, by integrality.

Choose low l and high h, both among vertices with exact diagonals,
v_i=1+(u_i-alpha)/d+o(1/d), and only o(N) row entry mismatches.
Such vertices comprise 1-o(1) of each class by Markov's inequality
applied to the preceding L2 and Frobenius bounds. Among those pairs,
one has F_lh=K+1. In particular
F_ll=K, F_lh=K+1, F_hh=K+2 and v_h-v_l=(1+o(1))/d.
The anchor minor has determinant -1, so F is indefinite, and
f(lambda')<0. The columns at l,h form a basis of its image.

Define integral vectors
y=F(e_h-e_l), z=F e_l-K y,
where e_i is the standard coordinate vector. Then
y_l=y_h=1, z_l=0, z_h=1, and the anchor columns and symmetry imply exactly
    F=K yy^T + yz^T+zy^T.                                  (1)
Indeed the right side recovers both columns and has image contained
in the same two-dimensional space. The difference has all entries
in its l,h rows zero, so each of its columns is zero by the nonsingular
anchor evaluations. The chosen rows show y=1,z=u on all but o(N) vertices.

The anchor difference is isotropic:
(e_h-e_l)^T F(e_h-e_l)=0.
For unit Perron vector p=v/||v|| and unit conjugate eigenvector w,
    f(lambda)(p_h-p_l)^2 = -f(lambda')(w_h-w_l)^2.
The principal part of y has every coordinate 1+o(1) uniformly:
it equals [f(lambda)(v_h-v_l)/||v||^2] v. The secondary part has
squared norm
    |f(lambda')| f(lambda)(p_h-p_l)^2 = O(sqrt(d)),
using p_h-p_l=O(1/d^2). If an integral coordinate y_i differs from
1, its absolute deviation is at most four times the squared
secondary coordinate (the principal coordinate is within 1/2 of 1).
In particular for E={i:y_i !=1}, with e=y-1,
    |E| <= ||e||_1 = O(sqrt(d)).                             (2)
This improves the o(N) entry-error set to a tiny exact integral support.

## 3. Exact transport outside the exception neighborhood

Since F is a polynomial in A, its column space is invariant under A.
Write Ay=P y+Q z and Az=R y+S z. The integer anchor evaluations
show these coefficients are integers. Call a vertex clean if it is
outside E union N_G(E). This removes O(d^(3/2))=o(N) vertices.
There are clean vertices from each degree class with z=u (by the row
agreement). At them Ay=A1=g and y=1, hence P=d and Q=1 exactly.
Consequently for every vertex
    z=Ay-dy.
For all clean vertices y=1,z=u. For every vertex outside E,
    z_i=u_i+(Ae)_i,     |(Ae)_i|<=||e||_1=O(sqrt(d)).        (3)

A graph-specific bound used below: for any w outside E, the number
of its nonclean original neighbors is at most 2|E|. At most |E| are
directly in E. For each x in E the pair x,w is distinct and has at
most one common neighbor, giving at most |E| neighbors in N_G(E).
This uses the C4-free property even when E is non-independent.

Take a clean high vertex v (degree d+1). For any clean u distinct
from v that is neither adjacent to v nor in L(v), the exact identity
    A^3 = AJ+A diag(g-1)-AL
and the entry formula (1) give
    d+u_u+a-(AL)_{uv}=K+u_u+1=d+a+u_u.
Thus (AL)_{uv}=0. The same zero holds on every original edge uv:
any neighbor of u in L(v) would share u as a common neighbor with v.
It follows that if w is any leave neighbor of v, each clean original
neighbor of w, except possibly v itself, belongs to L(v).

If w were outside E, this would force
    ell_v>=g_w-2|E|-1>=d-O(sqrt(d)).
But g_v=d+1 and g_i>=d give
    ell_v=N-1-sum_{i adjacent v}(g_i-1)
        <= N-1-(d+1)(d-1)=floor(d/2)+eta.
Contradiction for large d. Hence L(v) is contained in E, for every
clean high v. No clean vertex has an original neighbor in E. Therefore
every original edge at every clean high vertex belongs to a triangle.
The C4-free induced neighborhood is a matching, so the number q_v of
triangle edges at v is even; for these high vertices q_v=d+1.
This immediately excludes all even d.

## 4. Odd d: force a completely explicit cubic

Assume d odd. The diagonal of (1) at a clean high vertex is K+2.
Since (A^3)_vv=q_v and A_vv=0, the exact diagonal equation reads
    d+1+a(d+1)+c=K+2,
so c=-ad. Such a vertex has at least d+1-2|E| clean neighbors,
all in triangles. On an original edge xy the number of length-three
walks equals g_x+g_y-1 (a nonbacktracking length-three walk would
create a C4); the common-neighbor count epsilon_xy is 0 or 1.
Thus comparing (1) on a clean triangle edge gives
    2d-1+a+b=K,
hence b=-d and f(X)=(X+a)(X^2-d).

For any w outside E, formula (3) and the diagonal of (1) give
    q_w=d+a-1+(2-a)u_w+2(Ae)_w=d+O(sqrt(d)).
If v is a clean original neighbor of w, the exact edge identity gives
    (Ae)_w=a(epsilon_vw-1).
If (Ae)_w is nonzero, none of the clean neighbors of w belongs to
a triangle edge at w. Its triangle-edge degree is then at most
2|E|=O(sqrt(d)), contradicting the preceding diagonal estimate.
We conclude Ae=0 outside E.

A clean low vertex exists, and its degree d is odd, so at least one
of its original edges has no common neighbor (neighborhood matching
parity). Its endpoint w is outside E and has (Ae)_w=0. On this edge
epsilon=0, hence the edge correction forces a=0. We have proved
    f(X)=X^3-dX.

## 5. Final integer trace contradiction

Let Y be the matrix of columns y,z; by (1) F=Y H Y^T with
H=[[K,1],[1,0]]. In the invariant basis (y,z), A has matrix
M=[[d,R],[1,S]]. Symmetry of AF=FA implies M H=H M^T
(since Y has full column rank). Its off-diagonal equality gives
d=K+S, or S=d-K=1-a. Hence the trace of the principal conjugate
sector is d+1-a=d+1. All other eigenvalues are 0 or +/-sqrt(d),
by the exact forced cubic. The zero trace of the hollow adjacency
matrix implies
    d+1+m sqrt(d)=0
for an integer multiplicity difference m. Squaring gives
    d m^2=(d+1)^2,
which would imply d divides 1, impossible for d>1.

This completes the irregular theorem at both nearest bands, including
both parities, for all sufficiently large d. The argument is
asymptotic and no explicit full threshold is extracted. It uses the
preceding G25 cubic rank/Perron estimates as mathematical inputs,
not as completely formalized graph theorems. The new Lean module
formalizes the exact anchor algebra, isotropic energy, integral
rounding, finite graph exception-neighborhood bound and transport,
edge/diagonal elimination and final integer trace contradiction.
No canonical Ramsey proof or publication is claimed.
