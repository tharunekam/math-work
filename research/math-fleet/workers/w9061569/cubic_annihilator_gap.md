# Cubic-annihilator rank gap at the fixed Ramsey bands (G25)

This is a partial graph obstruction, not a proof of Erdős 552(ii). It applies
to actual simple C4-free graphs, independently of the ordinary-leave rounded
cuts of W103. For the usual Hoffman polynomial identity for regular graphs
with four eigenvalues, see van Dam, *Regular graphs with four eigenvalues*,
https://research.tilburguniversity.edu/files/519668/659.pdf (Section 3).
The robust rank bound and irregular Perron correction below are the new
research obligation; comprehensive novelty is not claimed.

## Statement

Fix j >= 0 and eta in {0,1}; let
N = (d+j)^2 + floor((d+j)/2) + eta.
Write A for the adjacency of a simple C4-free graph of minimum degree d,
D for its maximum degree, g_v for degrees, and alpha = mean(g_v-d).
For large d let lambda be the positive principal eigenvalue, which is simple
and strictly largest in absolute value. Let B^2 = D-1+max_v ell_v, where ell_v
counts other vertices with zero common neighbors. Every nonprincipal
eigenvalue has absolute value at most B.

For any monic integer cubic f whose roots all have modulus at most B, let r
be the multiplicity of nonprincipal adjacency eigenvalues on which f is
nonzero. Uniformly for fixed j,
dist(alpha-1/2,Z) <= 8(2j+5/2)^(3/2) sqrt(r/d) + O_j(d^(-1/2)).
For regular graphs this implies
liminf r/d >= 1/[256(2j+5/2)^3].
An explicit finite regular version is r >= d/[65536(j+1)^6] for
d >= 10000(j+1)^4.

For monic integer quadratics with roots of modulus at most B, r = o(d) is
impossible for arbitrary minimum-degree witnesses. In particular for all
sufficiently large d (depending on j), **every such graph, regular or
irregular, has at least five distinct adjacency eigenvalues**.

## Basic graph and spectral identities

Write K=N-d^2, L for the zero-codegree off-diagonal adjacency matrix, and
ell_v for its row sum. The C4-free condition gives
A^2 = J + diag(g_v-1) - L,
ell_v = N-1 - sum_{w adjacent v}(g_w-1).
Hence D <= (N-1)/(d-1)=d+O_j(1), max ell_v <= N-1-d(d-1)=O_j(d).
The perturbation of J in A^2 has operator norm at most B^2, where
B^2 <= (2j+5/2)d+O_j(1). By min-max, only one eigenvalue of A^2 can exceed
B^2, and the largest is >= d^2 by the Rayleigh bound for A. Thus the graph
is connected (two components would give two eigenvalues >= d), its Perron
eigenvalue lambda in [d,D] is simple and all others have modulus <= B.

Let s=mean(g_v)=d+alpha, t=tr(A^3)/N, and p=tr(A^4)/(Ns).
The neighborhood of each vertex induces a matching, so 0<=t<=s.
Using the binary off-diagonal entries of A^2,
tr(A^4)=sum_v(2g_v^2-g_v), hence p=2s-1+O_j(1/d).
For adjacent u,v, exactly g_u+g_v-1 length-three walks connect them (any
nonbacktracking such walk would make a C4). This also gives the exact
edge ledger for the rank-zero case.

## Regular trace and integer-gap ledger

For f(X)=X^3+aX^2+bX+c, put gamma=f(d)/N and R=f(A)-gamma J.
Its rank r counts exactly the remaining nonprincipal multiplicities.
Since |a|<=3B and |f(x)|<=8B^3 for |x|<=B, set M=8B^3.
Let delta0=tr(R)/N, delta1=tr(AR)/(Nd), H=N-d-1 and z=d-1+a.
The trace formulas give delta0=t+ad+c-gamma and
delta1=2d-1+at/d+b-gamma. Substitute in f(d)=N gamma to obtain
H(z-gamma)=(K-1)z+(a+1)t-d delta1-delta0.
The errors obey |delta0|<=r M/N, |delta1|<=r BM/(Nd).
For r=O(d), H=d^2+O_j(d) and K=(2j+1/2)d+O_j(1) show
gamma=z-(2j+1/2)+O_j(d^-1/2). Thus each entry of R, an integer minus gamma,
has absolute value at least 1/2-o(1). Therefore
r M^2 >= ||R||_F^2 >= (1/4-o(1)) N^2,
giving liminf r/d >= 1/[256(2j+5/2)^3]; subsequences with r/d unbounded
need no estimate.

For the explicit finite regular result let h=j+1, d>=10000 h^4.
Then 1<=K<=2h d, B<=2h sqrt(d), |a|<=6h sqrt(d),
|2K-2-(4j+1)d|<=4h^2. If r>d the stated bound is immediate.
Otherwise the twice-scaled deviation
|2H(z-gamma)-(4j+1)H|
is at most
4h^2 d + 2|a|(K-1+d)+2d+(4j+1)(K-1)+2rM(B+1)/N
<=36h^2 d sqrt(d)+14h^2 d+384h^4 d
<=0.3998 d^2 < H/2.
Consequently dist(gamma,Z)>1/4. From M^2<=4096 h^6 d^3,
r>=N^2/(16M^2)>=d/(65536 h^6).
This is an exact arithmetic bound; it is deliberately conservative.

## Irregular Perron correction

Use the positive Perron vector v normalized to mean 1, and write e=v-1,
P=vv^T/||v||^2, u_v=g_v-d (an integer), alpha=mean u.
The A^2 equation gives
(lambda^2-g_i+1)v_i=N-sum_{L(i)} v_k.
It bounds v_max<=N/(d^2-D+1)=1+O_j(1/d) and
v_min>=(N-max ell*v_max)/(D^2-d+1)=1-O_j(1/d).
Thus ||e||=O_j(sqrt(N)/d), e perpendicular 1, and
lambda=mean(g_i v_i)=s+O_j(1/d).
On the complement of the Perron vector A has norm <=B. Also
|<e,v/||v||>|=||e||^2/||v||=O_j(sqrt(N)/d^2).
Hence ||Ae||=O_j(sqrt(N)/sqrt(d)).
The eigenvector equation lambda e=(u-alpha 1)+(s-lambda)1+Ae now yields
||e-(u-alpha 1)/d||=O_j(sqrt(N)/d^(3/2)).

For the same cubic f let gamma=f(lambda)/N and R=f(A)-f(lambda)P.
Its rank is r; its Frobenius norm is <=sqrt(r) M.
Let delta0=tr(R)/N and delta1=tr(AR)/(Ns). They satisfy
delta0=t+a s+c-gamma,
delta1=p+a t/s+b-lambda gamma/s.
Substitution into f(lambda)=N gamma gives exactly
(N-1-lambda^2/s)gamma =
lambda^3+a lambda^2-lambda p-a lambda t/s-a s-t+lambda delta1+delta0.
If r<=d the errors satisfy delta0=O_j(sqrt(d)), delta1=O_j(1).
Because lambda=s+O_j(1/d), gamma=O_j(d), p=2s-1+O_j(1/d),
this becomes
(N-s-1)gamma=s(s-1)(s-1+a)-(a+1)t+O_j(d).
Put z=s-1+a. The difference from z is
gamma=z-[(N-s^2-1)z+(a+1)t]/(N-s-1)+O_j(1/d).
Since N-s^2=(2j+1/2-2alpha)d+O_j(1), it follows that
gamma=d+a-1-2j-1/2+3alpha+O_j(d^-1/2).

The principal projector is not exactly J/N. In Frobenius norm,
f(lambda)P = (gamma-2alpha)J + u 1^T + 1 u^T + error,
||error||_F=O_j(N/sqrt(d)).
Indeed gamma/d=1+O_j(d^-1/2), and expand
gamma(1+e)(1+e)^T/(1+||e||^2/N) using the preceding norm estimate.
The matrix Z=f(A)-u 1^T-1 u^T is integral. Therefore
N dist(gamma-2alpha,Z) <= ||Z-(gamma-2alpha)J||_F
<= sqrt(r) M + O_j(N/sqrt(d)).
The displayed gamma expansion and B^2 bound give the asserted distance
inequality. For r>d it is automatic because distance to the nearest
integer is <=1/2. This is a graph-specific condition, not just a scalar
algebraic-factor trace inequality.

## Quadratic obstruction for arbitrary degrees

Suppose along a sequence d -> infinity there is a monic integer quadratic
q with bounded roots as above and r_q=o(d). Padding by X gives a cubic
with r<=r_q, so dist(alpha-1/2,Z)->0.

But q(lambda)P has all entries 1+O_j(d^-1/2) (q(lambda)/N=1+O_j(d^-1/2)).
The remainder q(A)-q(lambda)P has squared Frobenius norm <=r_q (2B)^4
=o(Nd). Since q(A) is integral, only o(Nd) of its entries differ from 1.
Each nonadjacent zero-codegree ordered pair has entry zero.
On an original edge, q(A) has entry epsilon+a2 where epsilon=0 or 1
is its common-neighbor count and a2 is the integral linear coefficient.
Since there are Ns~Nd ordered edges, a2 must be 0 or 1 eventually.
If a2=0, all but o(Nd) original ordered edges are triangle edges;
if a2=1 all but o(Nd) are nontriangle edges.
The mean leave degree is exactly N-1-mean(g_v(g_v-1))
=(2j+3/2-2alpha)d+O_j(1).
All nonadjacent zero-codegree pairs are exceptional, so the normalized
mean leave degree tends to zero in the first case and one in the second.
It follows that alpha is within o(1) of j+3/4 or j+1/4, respectively.
Both possibilities have distance 1/4 from the half-integers, contradicting
the cubic result. Thus no sequence with r_q/d -> 0 exists.

## Four distinct eigenvalues excluded, including irrational Perron case

If a graph has <=4 distinct eigenvalues and its principal eigenvalue is
rational, it is integral. The squarefree monic nonprincipal polynomial has
integer coefficients (Galois conjugacy); pad with X to a cubic f. Then
f(A)=f(lambda)P is an integral positive rank-one matrix. Such a matrix is
mu ww^T with mu a positive integer and w a primitive positive integer
vector: each integral column is an integral multiple of w by Bezout,
symmetry gives the common rational multiplier, and primitivity gives its
integrality. Its diagonal entries are O_j(d) since f(lambda)~d^3 and
P_ii~1/N. Thus max w_i=O_j(sqrt(d)). The Perron ratio estimate gives
max w_i/min w_i=1+O_j(1/d), so max w_i-min w_i=O_j(d^-1/2)<1.
The integral vector is constant, and A is regular. The regular rank bound
contradicts r=0.

If the principal eigenvalue is irrational, its monic irreducible factor
has degree >=2 and multiplicity one, because the principal eigenvalue
is simple. At most two distinct roots lie outside that factor. Their
squarefree product is monic integral, of degree at most two; pad with X
to a quadratic q. Every nonprincipal eigenvalue not killed by q is a
conjugate of lambda, with multiplicity one. Thus r_q<=3, contradicting
the quadratic obstruction along any unbounded sequence. This proves the
five-distinct-eigenvalues requirement for all sufficiently large d.

## Validation and limitation

The exact integer/rational audit checks local walks on 111 genuine graphs,
including 85 irregular controls; 105 polynomial ledgers on 26 regular
controls; 13 zero-rank cases and 92 nonzero-rank cases; 26 small nearest-band
polynomial controls; and 1212 finite parameter certificates for j=0..100.
No large-band graph is asserted to exist. The regular finite arithmetic is
exact, and the irregular result is asymptotic. The proof above is mathematical,
not an end-to-end formalization. In particular, unrestricted graphs with five
or more distinct eigenvalues remain possible; this does not prove forbidden
orders for every offset, or solve the canonical Ramsey statement.
