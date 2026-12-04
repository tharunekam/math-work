# Sharp leading defect bound and actual graphs at the odd-slack orders

Date: 2026-12-04 UTC. Worker w18, Erdős 552(ii).

These are paper proofs from the already verified counting and defect
identities, together with an explicit finite-field construction. They have
not been formalized in Lean. The existing verified Lean files are unchanged.
The root conjecture is not resolved.

## 1. A stronger necessary bound: average defect at least d-O_k(sqrt(d))

Fix an integer k>=1 and let G be C4-free with

    N=d^2+2kd+1, minimum degree at least d, d>=2k+3.

Use the notation in ROOT_RANGE_VARIANCE.md: e_v=degree(v)-d, mu=average(e),
x=e-mu*1, sigma^2=||x||^2/N, s_v=degree_E(v), and S=average(s). Here
r=(2k+1)d. Set

    M=2k+1,
    L0^2=(2k+2)d+2k,
    eta=sqrt((2k+1)(k+1)((2k+2)d+2k))/d.

Then

    mu <= k+eta,                                             (1)
    S >= d-2k^2-(2d+2k)eta.                                 (2)

In particular, for fixed k and d tending to infinity through feasible
orders,

    limsup mu <= k,      liminf S/d >= 1.                    (3)

This is stronger than the earlier positive constant bound on S/d. The
leading coefficient 1 is optimal: Section 2 supplies actual graphs with
S/d tending to 1 for every fixed k.

### Proof

The local excess budget gives e_v(d-1)<=r. Because d-1>M, this implies
0<=e_v<=M. Thus Delta<=d+M. The same matrix argument as in the variance note
gives

    ||A x||^2 <= (Delta-1+r)||x||^2 <= L0^2 N sigma^2.        (4)

If mu<=k, (1) already holds. Otherwise write mu=k+epsilon with epsilon>0,
and let H={v:e_v>=k+1}, f=|H|/N. Then f>0. The exact nonnegative defect
row budget gives

    (A x)_v = r-mu*d-(d-1+mu)e_v-s_v.

For v in H,

    (A x)_v <= -epsilon*d+(1-mu)(k+1)
              <= -epsilon*d,                              (5)

since k>=1 and mu>k. Therefore ||A x||^2>=N f epsilon^2 d^2.

The bounded integer excesses also imply

    sigma^2 <= M(M-k)f.                                    (6)

For completeness, put y_v=e_v-k and write y_+=max(y,0), y_-=max(-y,0).
Here y_+<=M-k, y_-<=k, and average(y_-)=average(y_+)-epsilon. Consequently

    average(y^2)
      <= (M-k)average(y_+)+k average(y_-)
      = M average(y_+)-k epsilon
      <= M(M-k)f.

Subtracting epsilon^2 proves (6). Combine (4)--(6) and cancel f>0 to get
epsilon^2 d^2<=L0^2 M(M-k), which is (1).

Finally the exact average row identity is

    S=r-(2d-1)mu-average(e^2).

Using e^2<=M e and (1),

    S >= (2k+1)d-(2d+2k)(k+eta)
      = d-2k^2-(2d+2k)eta.

This proves (2)--(3). No regularity, defect bipartiteness, or plane
completion is assumed.

## 2. Infinitely many actual graphs at every fixed odd-slack parameter

For each fixed integer k>=1, and for every sufficiently large odd prime
power q, there is a C4-free graph G with

    |V(G)|=q^2-k^2+1,      minimum degree >=q-k.              (7)

Setting d=q-k makes the order exactly d^2+2kd+1. Thus, for every k, there
are infinitely many feasible d on the same order sequence used in the
variance argument. This does not disprove Erdős 552(ii): that conjecture
only asks for infinitely many suitable Ramsey parameters, and different
values of d may still provide them. It does disprove a proposed argument
that would exclude all sufficiently large d on this entire sequence.

### 2.1 Explicit polarity and the first deletion

Work over the finite field F_q, q odd. The vertices of the projective
plane PG(2,q) are nonzero triples modulo nonzero scalar multiplication.
Use the nondegenerate symmetric bilinear form

    B((x,y,z),(x',y',z'))=xz'+zx'-2yy'.

Join distinct projective points when B=0. Two distinct points have at most
one common neighbor, because their two distinct polar lines meet in one
point. The graph is therefore C4-free.

Its absolute conic is

    C={[(1,a,a^2)]:a in F_q} union {[(0,0,1)]}.

Equivalently, C is xz-y^2=0. It has q+1 points. A nonabsolute vertex has
degree q+1: its polar line has q+1 points and does not contain the vertex
itself. A polar line meets C in either zero or two points. The tangent case
would have an absolute pole, which has already been excluded.

Delete C. The resulting graph G0 has q^2 vertices and degrees q-1 or q+1.
In particular, its minimum degree is q-1.

### 2.2 The cases k=1 and k=2

For k=1 use G0 itself.

For k=2 also delete the three points

    [(2,1,0)], [(0,1,0)], [(0,1,2)].

They are the pairwise intersections of the tangents at the conic parameters
0, 1, and infinity. These tangents have equations

    z=0,       x+z-2y=0,       x=0.

All three deleted points are nonabsolute, since xz-y^2=-1. The line through
any two is one of these tangents, so their unique common neighbor in the
original polarity graph is the corresponding absolute conic point. That
point was already deleted. Therefore no remaining vertex is adjacent to
two of these additional three points. The extra deletion costs every
surviving vertex at most one neighbor. This gives q^2-3 vertices and
minimum degree at least q-2, as required.

### 2.3 All k>=3

Assume q>=k^2-1. Choose k^2-1 distinct parameters a and additionally delete
the points

    [(1,a,a^2+1)].

They are all nonabsolute since xz-y^2=1. Every projective line meets this
set in at most two points: substituting the coordinates into a line
alpha*x+beta*y+gamma*z=0 gives

    gamma*a^2+beta*a+(alpha+gamma)=0,

a nonzero polynomial of degree at most two. It cannot be the zero
polynomial unless alpha=beta=gamma=0, which is not a line.

The neighborhood of any vertex lies on its polar line, so these deletions
cost at most two additional neighbors per survivor. The resulting graph
has exactly q^2-k^2+1 vertices and minimum degree at least q-3>=q-k.
This proves (7).

## 3. Exact degree, variance, and defect formulas when k=1

There are q(q+1)/2 external vertices X (each on two conic tangents) and
q(q-1)/2 internal vertices I (on no conic tangent). The first count follows
by pairing the q+1 tangents: two meet at a unique external point, and no
three pass through one point. After deleting C,

    degree_G0(v)=q-1 for v in X,
    degree_G0(v)=q+1 for v in I.

The defect graph has an especially concrete description. Identify each
external vertex with the unordered pair of conic tangents through it.
Two retained vertices lose their unique old common neighbor exactly when
that neighbor is absolute. Thus E[G0] is L(K_{q+1}) on X, with every point
of I isolated. In particular,

    degree_E(v)=2(q-1) for v in X,
    degree_E(v)=0 for v in I.

For baseline d=q-1, the excess e is zero on X and two on I. Hence

    mu=(q-1)/q,
    sigma^2=1-1/q^2,
    S=q-1/q,
    |E(E)|=(q^3-q)/2.                                     (8)

These graphs are mixed-degree graphs, not regular graphs. Their average
degree in G0 and average degree in E are both q-1/q.

The covariance calculation can be tested exactly. Every X vertex has
(q-1)/2 neighbors in each class, and every I vertex has (q+1)/2 neighbors
in each class. This follows from the exact row budget, or directly from
the conic incidence counts. With x=e-mu*1 one gets

    A x=(1/q)x+(1-1/q^2)*1,
    x^T A x=(1/q)||x||^2,
    ||A x||^2=||x||^2,
    mu*S=d*sigma^2.                                      (9)

Also e_v s_v=0 identically, so the nonnegativity step in the covariance
bound is an equality. The general estimate L=sqrt(4q-3) is loose as an
absolute bound for this particular x, but its O(sqrt(q)) error is lower
order than the coefficient d. The covariance inequality is therefore
asymptotically sharp at these graphs, and (3) is sharp in its leading term.

## 4. Sharpness for every fixed k

The additional deletion set has the fixed size m=k^2-1, independent of q.
The total degree of G0 is q^3-q. Deleting m vertices changes that total to

    q^3-q-2 sum_{v in T}degree_G0(v)+2 e_G0(T)
      = q^3-(2m+1)q+O_k(1).

Dividing by the new order q^2-m gives average degree

    q-k^2/q+O_k(q^-2).

Thus, with d=q-k, mu tends to k. Every excess remains bounded in terms of
k, so the exact summed row identity gives S/d tending to 1. Moreover,
only O_k(q) of the q^2-m vertices lose an additional neighbor; the two
original degree classes each have density tending to 1/2. Therefore the
excess variance tends to 1 as well.

## 5. Finite exact checks

The adjacent script check_polarity_countermodels.py constructs projective
points over prime fields, deletes the stated sets, and checks every
distinct pair for codegree at most one. It also verifies the exact order,
minimum degree, and all formulas in (8) for k=1.

The recorded run checked twelve (q,k) cases, including k=1,2 at q=3 and
q=31, k=3 at q=11 and q=31, k=4 at q=17, and k=5 at q=29. All assertions
passed. See polarity-countermodel-checks.json for the exact degree counts
and rational means/variances. This is supplementary finite evidence,
not a formal Lean checker receipt for the infinite construction.
