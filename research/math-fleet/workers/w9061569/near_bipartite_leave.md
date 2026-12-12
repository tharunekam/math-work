# Near-bipartite leave spectral/lattice obstruction (G23, 2026-12-12)

Research lemma, not a solution of Erdos552.erdos_552.parts.ii. This is a different
direction from shifted-rank, cubic moments, twin, and packing work. W103's
rounded-cut attribution and earlier receipts are unchanged.

## 1. Finite regular theorem: arbitrary (not necessarily balanced) cut

Let G be a simple d-regular C4-free graph of order N. A is its adjacency
matrix and L its leave matrix (distinct vertices with no common neighbor).
Set r=N-1-d(d-1), M=d-1+r. Thus L is r-regular,
A^2=(d-1)I+J-L, and AL=LA. In particular on the space perpendicular
to 1, the quadratic form of L is at most (d-1)I and the norm of A is
at most sqrt(M).

Take a nontrivial cut with sign vector s, m=sum(s)/N, and E internal
leave edges (counted once, on either side). Write epsilon=2E/N,
h_i for the same-side leave degree, h=max h_i, W=mean(h_i^2),
w_i=s_i h_i, and C for the internal leave adjacency. Then

    Ls=-r s+2w, W<=h epsilon, r |m|<=epsilon,
    ||C||<=min(h,sqrt(2E)).

The last imbalance inequality follows by summing signed leave degrees.
Let g=r-d+1-2 min(h,sqrt(2E)); suppose g>0.

Let v=As and let c_+,c_- be its two conditional means. Define
a=(c_+-c_-)/2, y=v-a s-(d-a)m 1 and V=||y||^2/N.
Thus y is perpendicular to both 1 and s. The number a is the
Rayleigh quotient of A on s-m 1, so |a|<=sqrt(M). Commuting A and L
and projecting to 1-perp gives

    (L+rI)y = 2 P(A-aI)w,       P=I-J/N.

For S=diag(s) we have SLS=-L+2C. Since Sy is perpendicular to 1,
the quadratic form of L+rI on y is at least g ||y||^2.
Cauchy--Schwarz, and ||P(A-aI)P||<=2 sqrt(M), therefore give

    g^2 V <= 16 M W <= 16 M h epsilon.             (1)

This is valid also if V=0, without division by V.

From the exact norm identity for As,

    (1-m^2)(M-a^2)=2 epsilon+V-2r m^2,

so 0<=M-a^2<=(2 epsilon+V)/(1-m^2).

All entries of As belong to d+2Z. An elementary lattice variance
lemma says: for a random variable X on a+2Z, with mean c and
variance v, the distance of c to its nearest lattice point is at
most min(1,v). Indeed if c=k+x, k and k+2 consecutive lattice
points, 0<=x<=2, then (X-k)(X-k-2)>=0 pointwise, yielding
v>=x(2-x)>=min(x,2-x). Choose q_+,q_- nearest to c_+,c_- in d+2Z
and q=(q_+-q_-)/2 in Z. The group variance weights give

    |a-q|<=min(1,V/(1-|m|)).

Consequently the exact regular square-distance restriction is

    dist(M, {q^2:q in Z})
       <= (2 epsilon+V)/(1-m^2)
          +(2 sqrt(M)+1) V/(1-|m|),                (2)

with V bounded by (1). This uses actual adjacency row sums, not just
PSD or a prescribed Gram spectrum. If E=0 and r>d-1, then m=0,
V=0, and M is a square of an integer congruent to d modulo 2.
This includes the exact bipartite-leave case without needing
connectedness as an extra assumption.

## 2. Irregular extension, including parity correction

Now G has min degree d>=2, max degree D, surplus t_i=g_i-d,
sigma^2=mean(t_i^2), mu=mean(t_i), B=D-d, and the same r,M as above
(r is the reference maximum leave degree, not the actual row sum).
The exact leave degree vector is

    ell = r 1-u,       u=(d-1)t+A t.

K=L-diag(t) satisfies A^2=(d-1)I+J-K and
AK-KA=AJ-JA. Its absolute row sums ell_i+t_i<=r, hence on 1-perp
||Ax||<=sqrt(M)||x|| and K's quadratic form <=(d-1)I. These
statements do not require A to preserve 1-perp.

For any cut, r|m|<=epsilon+mean(u), because the signed sum of
actual leave degrees has absolute value at most 2E. If N is even,
move |m|N/2 vertices to balance the cut. The new average internal
leave degree epsilon' satisfies

    epsilon' <= 2 epsilon+mean(u),
    mean(u)=(2d-1)mu+sigma^2.                       (3)

Indeed one move adds at most r internal leave edges. Empty cuts
also obey the inequality, although the small-defect regime already
makes both sides nonempty.

For the balanced cut now write s, h_i, h, C, epsilon' for the
new data. Put a=s^T As/N, beta=1^T As/N, y=As-a s-beta 1,
V=||y||^2/N, z=(K+rI)s, Z=||z||^2/N.
Here |beta|<=mu, |a|<=sqrt(M); z_i=s_i(u_i-t_i+2h_i).
The exact energy equation is

    M-a^2=(2d-2)mu+sigma^2+2 epsilon'+V+beta^2.       (4)

Let v0=d t+A t, so K1=r 1-v0. The commutator gives
P(K+rI)y=P(A-aI)z+beta P v0. Decomposing z into its centered
and constant parts gives the norm bound

    ||P(A-aI)z||/sqrt(N) <= (2 sqrt(M)+sigma) sqrt(Z),
    sqrt(Z) <= (d-2+D) sigma+2 sqrt(h epsilon'),
    ||v0||/sqrt(N) <= (d+D)sigma.

Conjugation by diag(s) gives SKS=-K+2C-2diag(t).
Thus for g=r-d+1-2 min(h,sqrt(N epsilon'))-2B>0,

    g sqrt(V) <= (2 sqrt(M)+sigma)
                    ((d-2+D)sigma+2 sqrt(h epsilon'))
                 +mu(d+D)sigma.                    (5)

Importantly, As itself does NOT have common parity in an irregular
graph. Use v*=As-t instead, whose coordinates lie in d+2Z.
For its balanced-group slope a* and residual variance V*,

    |a*-a|<=mu,       sqrt(V*)<=sqrt(V)+sigma.

The second fact is the contractivity of orthogonal projection
onto the complement of span(1,s). The same lattice lemma on
v* gives q in Z, |a*-q|<=min(1,V*), so |a-q|<=mu+min(1,V*).
Equations (4),(5) therefore imply

    dist(M,squares) <= (2d-2)mu+sigma^2+2 epsilon'+V+beta^2
                  +(2 sqrt(M)+mu+1)(mu+V*).         (6)

This is a finite graph-level restriction permitting arbitrary
irregularity and unbalanced cuts, provided the explicit gap
after balancing is positive.

## 3. Infinite fixed-offset exclusions and simultaneous offsets

Set m0=4k, N=m0^2+m0/2=16k^2+2k, and d=m0-j
for a fixed nonnegative integer j. Then

    M=(8j+10)k-j^2-2j-2,
    M/d -> kappa=2j+5/2, r/d -> b=kappa-1,
    (r-d+1)/d -> gamma=kappa-2>0.

For every fixed j take k nearest to the solution of
M=q^2+q+1/2 as q grows through positive integers. Rounding k
changes M by at most (8j+10)/2, and hence
dist(M,squares)/sqrt(d) -> sqrt(kappa). All these are even
orders, with d unbounded.

For regular witnesses, (1),(2) show two independent exclusions
on this subsequence for all sufficiently large d:

    epsilon <= gamma^2/(256 kappa b)    is impossible;
    h <= gamma sqrt(d)/(8 sqrt(kappa))  is impossible.

For the first, use h<=r and sqrt(N epsilon)/d<=sqrt(epsilon)+o(1).
The gap divided by d is at least 7gamma/8-o(1), and (1) bounds
V asymptotically by 4/49. The right side of (2) divided by sqrt(d)
has limsup at most (8/49)sqrt(kappa), since |m|<=epsilon/r=o(1).
For the second, use epsilon<=h and g/d>=gamma-o(1). Then the
limsup of V is at most 1/4 and the normalized square-distance
bound is at most gamma/(4 sqrt(kappa))+sqrt(kappa)/2
<3 sqrt(kappa)/4. Both contradict the chosen square separation.
The conclusions apply to every cut, not merely a putative
balanced bipartition.

For irregular witnesses, write H=sum_i t_i^2/d. At these near-square
orders the two-walk packing inequality D(d-1)<=N-1 bounds B=O_j(1).
If H+epsilon -> 0, then sigma^2=o(1/d), mu<=sigma^2 (integer
nonnegative surplus), mean(u)=o(1), and (3) makes epsilon'=o(1).
Consequently g/d -> gamma, (5) gives V=o(1), and V*=o(1).
Equation (6) is then o(sqrt(d)), contradicting square separation.
In particular a bipartite leave would require Omega_j(d)
total squared original-degree surplus, and since B is bounded
it would require Omega_j(d) vertices of degree above d.
More generally one cannot have both o(d) squared surplus and
o(N) internal leave edges, regardless of their distribution.

There is a simultaneous version for every fixed J>=0.
For k in [K,2K] and j=0,...,J let M_j(k) be the above affine
function with slope A_j=8j+10. Fix tau=1/(8(J+1)).
For each j, the number of k in this interval with M_j within
tau sqrt(K) of an integer square is at most

    (sqrt((2A_j+1)K)+O_j(1)) (2 tau sqrt(K)/A_j+1).

Divide by K and use sqrt(2A_j+1)<=A_j: the limsup proportion
is at most 2 tau for each j. The union bound gives <=1/4
for all j together. Thus choose unbounded k so that all
M_j are separated from squares by at least tau sqrt(K)
>=lambda_J sqrt(d_j), with lambda_J=tau/3 (d_j<=8K).

At these common orders every graph with min degree >=4k-J
has d=4k-j for some 0<=j<=J: the two-walk bound excludes d>=4k+1.
By the finite irregular argument and a finite-subsequence
contradiction there is a positive constant eta_J such that,
for all sufficiently large chosen k, every actual C4-free G
of such minimum degree and every cut obeys

    (sum_i (g_i-d)^2)/d + 2E/N >= eta_J.              (7)

A conservative explicit choice is

    eta_J = 1/[98304 (J+1)^2 (4J+5)^2].

To see this, suppose along a fixed-j subsequence H+epsilon<=delta,
where delta=eta_J. As N>=d^2 and mu<=sigma^2, mean(u)<=2H
exactly, so epsilon'<=2delta. Also d sigma^2<=delta and B=O_J(1).
For gamma>0, delta<=gamma^2/32, the gap in (5) divided by d
has liminf at least gamma/2. Its right side divided by d has
limsup at most 4 sqrt(kappa)(sqrt(delta)+sqrt(2b delta)).
It follows that

    limsup V <= 128 kappa(1+2b)delta/gamma^2.

The bounded V and sigma,mu -> 0 imply V*<=V+o(1);
the energy term in (6) is bounded. The square-distance bound
divided by sqrt(d) has limsup at most

    256 kappa^(3/2)(1+2b)delta/gamma^2 <= lambda_J/4,

by gamma>=1/2, kappa<=2J+5/2, and the displayed choice of delta.
This contradicts simultaneous square separation. Since there
are finitely many j, it holds uniformly for all j for sufficiently
large selected k. No bound on how concentrated the internal
leave edges are was imposed in (7).

This is a structural exclusion simultaneously across the bounded
minimum-degree offsets, not universal nonexistence. Arbitrary
leaves can have quadratically many internal edges in every cut,
and arbitrary witnesses can have linearly many or more
higher-degree vertices. The canonical Ramsey root remains open.

## 4. Checks and limits

The regular audit checks exact rational commutation, energy,
rounding and variance on all applicable small atlas graphs and
projective-plane incidence graphs over prime fields 2,3,5,7,11,13,
including imbalanced and positive-defect cuts. The irregular
audit adds disjoint same-side matching edges to those incidence
graphs (which preserves C4-freeness), giving genuine degree
surplus controls with bipartite leaves. It checks balanced-cut
extraction and the corrected common-parity row vector As-t.
These are positive controls, not near-band extremal realizations.
The large affine-square profiles are arithmetic exclusion tests,
not graph enumeration. Six scalar integer/real auxiliary lemmas
in NearBipartiteLeave.lean accepted in actual pinned run
48954111218 after replacing an incompatible multiplication API
in the first attempt. Four more finite-sum and scalar lemmas in
NearBipartiteIrregular.lean accepted in run 48954652453 on the
first attempt. Actual compiler receipts are archived at
verification/g23/near-bipartite-and-original-receipts.json.
Graph extraction and asymptotic counting proof remain mathematical. No assertion of external novelty or
prize solution.

## Audit provenance

Local exact scripts and JSON outputs (each repeated byte-identically):

| artifact | SHA-256 | Git blob |
|---|---|---|
| erdos552_near_bipartite_leave_audit.py | cb12de236df71e1592c27237533825d5ace6a45762ceb05dafef70f63549ef14 | d38e6e17d8a32fa5b066d6caa4858db8cda26909 |
| erdos552_near_bipartite_leave_audit.json | 66f8fe1f53a6c411a229e511367810b1da535de40bdf916d5054a6f3c40ecd17 | a6d584d9211ed06e88b3ff5fe585c9a8adf31587 |
| erdos552_near_bipartite_irregular_audit.py | 3de23495586af756809701196ea987934f8899c9318f6a2e84e36080910ccbe4 | 07bb36c2d41fb59095eb0299b897430e9911acb6 |
| erdos552_near_bipartite_irregular_audit.json | 936fbead954acc3e8400b16142c4d9f55f88ae8fa3c72ca09d824d7699fa764c | 066540c97d075920fef0c4a2fb7c399a281c2c58 |

14 regular graphs, 224 cuts, 42 positive gaps, 33 positive-defect positive gaps, 20 Frobenius improvements; 726 arithmetic orders checked for each of the two regular exclusions. 14 irregular graphs, 98 ledgers, 54 initially unbalanced, 38 balanced cuts with zero internal leave edges, 52 nonzero signed surplus, 32 positive gaps and positive residual variances. Simultaneous-offset arithmetic: 84 intervals, 924 individual offsets, finite rational exclusion bounds at each (J=0,...,20; K=1000,10000,100000,1000000). Graph controls and arithmetic orders are not asserted to realize near-band witnesses. All four audit source/result files were archived on the worker branch. The actual returned Git blobs exactly match the local hashes above (regular source blank-line discrepancy corrected before final archive).
