# Exceptional even-trace quartic branch: exclusion by leave clique geometry (G25)

## Scope and theorem

Let G be a simple d-regular C4-free graph with
N=d^2+floor(d/2)+eta, eta in {0,1}, d>=10^8. Let q_v be the number
of triangle edges incident to v (twice its number of triangles).

If G contains a triangle, there is no monic integral quartic with
zero cubic coefficient annihilating all nonprincipal adjacency
eigenvalues. In particular, if G has at most five distinct adjacency
eigenvalues then q_v is constant. Equivalently, regular witnesses with
nonuniform triangle degrees require at least six distinct eigenvalues,
at arbitrary triangle density. This is a graph-level restriction,
not a solution of the Ramsey root. The triangle-free case was already
handled by quartic_affine_gap.md; preserve that attribution.

## Reduction

Let A be the original adjacency, L the zero-common-neighbor off-diagonal
leave, T the triangle-edge adjacency, P the distance >=3 adjacency,
F=L-A=P-T, s=N-1-d^2, l=d+s. Then

    A^2=(d-1)I+J-L,  L1=l1,  F1=s1.

All of A,L,F commute, and d is simple because every component has
order >=1+d(d-1) and two such components exceed N.

An integral monic nonprincipal quartic can be written using
W(X)=X^2+X-(d-1) as

    f=W^2+a X W+b W+c X+e.

The cubic coefficient is a+2. If f annihilates the nonprincipal
spectrum, f(A) is a constant multiple of J. Its entries are integral.
Since W(A)=J-F, this yields the exact integral equation

    F^2-a AF-bF+cA+eI=hJ.                          (1)

Taking its diagonal gives s+(a+2)q_v+e=h, since
(F^2)_vv=s+2q_v and (AF)_vv=-q_v. Thus nonconstant q_v forces a=-2.
A graph with at most five distinct adjacency eigenvalues has a monic
integral nonprincipal polynomial of degree <=4 (the squarefree
characteristic polynomial divided by X-d), padded by integral monic
factors to degree 4.

Assume a=-2 and G has a triangle. Replacing F by L-A in (1) gives

    L^2=(l-mu)I+mu J+(b-1)L+(t-mu)A,              (2)
    mu=h+1, t=mu-(b+c).

On pairs outside diagonal,A,L, L^2=mu. On original triangle edges
L^2=t, so t>=0; on original nontriangle edges L^2=b-1+t.
On L-edges not in A, L^2=b-1+mu. These parameters are integers.

Write q=mean(q_v) and H_v=(AL^2)_vv, H=mean(H_v). Commutation gives
H_v=(LAL)_vv=2 e_G(N_L(v)). The C4-free pair count inside the l-vertex
induced subgraph gives H_v<=l(1+sqrt(l))<=2d sqrt(d) for d>=10^8,
using l<=1.5d. Thus

    H_v=d t+(d-q_v)(b-1), H=d t+(d-q)(b-1).
    l^2=b l+mu(N-d-1)+d t.
    (s+q)b=l^2-mu(N-d-1)-H-d+q.                  (3)

The number of ordered pairs outside diagonal,A,L is N(d^2-d-q),
because union A,L has degree l+q_v. It is positive and at least
N(d^2-2d). Summing L^2 gives
0<=mu and mu(d^2-2d)<=l^2<=2.25d^2. For d>8 this forces
mu in {0,1,2}. Also s is between d/2-1.5 and d/2, hence
s>=.4999d, l>=1.4999d.

## Pointwise saturation and exclusion of mu=0,1

Use H<=2d sqrt(d)<=d^2/5000, N-d-1<=d^2, q<=d, d>=10^8.
From (3), for mu<=2,

    (s+q)b >= (1.4999^2-2-.0002-.0001)d^2
               > .2475d^2,
    s+q<=1.5d.

So b>=.165d and b-1>=d/7. The local ledger and t>=0 yield

    d-q_v<=14 sqrt(d) for every v, 0<=t<=2 sqrt(d).

In particular q>=.998d. Unlike a bound on the average, this forces
near triangle saturation at every original vertex.

If mu<=1, (3) gives b>=.82d by the same arithmetic replacing 2 by 1.
Every L-edge has >=b-1>=.81d common L-neighbors. A non-L off-diagonal
pair has at most max(mu,t)<=.0002d common L-neighbors. If two vertices
share an L-neighbor w, their common-L-neighbor sets inside N_L(w)
overlap in >=2(.81d)-l>=.12d vertices; therefore the pair must be an
L-edge. Thus L is a union of cliques of size l+1.

But any original neighborhood has at most one vertex in each such
clique (two distinct neighbors have a common original neighbor,
forbidden by L adjacency). The number of cliques N/(l+1) is <d
since N=d^2+s+1<d(d+s+1)=d(l+1). Contradiction. Hence mu=2.

## Nine-line geometry at mu=2

From (3), using l<=1.5d, N=d^2+s+1, s>=d/2-1.5, H>=0, q<=d,

    (s+q)b <= .25d^2+d+3.

Since s+q>=1.4979d, this gives b<=.169d (in fact a smaller bound).
Together with b>=.165d and 0<=t<=2sqrt(d) the exact entries (2) imply:

    every L-edge has between .164d and .170d common L-neighbors;
    every non-L off-diagonal pair has at most .001d common L-neighbors.

The following elementary local argument proves a clique geometry
without invoking an external clique-geometry theorem.

Fix v. In the induced L-graph on N_L(v), choose a maximum independent
set x_1,...,x_r. For each i let S_i be the closed neighborhood of x_i
inside N_L(v). Then |S_i|>=.164d+1, |S_i intersect S_j|<=.001d.
If r>=10 the first ten S_i have union at least
10(.164d+1)-45(.001d)>1.5d, impossible. Thus r<=9.
Maximality implies their union is N_L(v). The set U_i of vertices
in S_i only has size >=.164d+1-8(.001d)>.156d. It is a clique:
two nonadjacent vertices of U_i could replace x_i in the maximum
independent set, increasing its size. Extend {v} union U_i to a
maximal clique C_i; these are distinct because the x_i are independent.

Call every maximal clique of order >=.156d large. Distinct maximal
cliques intersect in <=.001d vertices: there is a nonadjacent pair
across their two differences, whose common-neighbor set contains
their intersection. If two large cliques shared an edge, the
endpoints would have >=2(.156d)-.001d-2>.170d common neighbors,
impossible. Thus an edge belongs to at most one large clique.

A vertex y in N_L(v) outside all U_i lies in at least two S_i.
There are <=36(.001d) such vertices. Since y has >=.164d neighbors
in N_L(v), it has >=.128d neighbors in the union of U_i, hence
>.001d in at least one U_i. If y were outside C_i, maximality
would give a nonneighbor in C_i, sharing >.001d common neighbors
with y, impossible. Hence every edge at v is covered by one C_i.
No other large clique through v can exist, by uniqueness on edges.
Every large clique through v has at most .170d+1 other vertices
(the common-neighbor upper bound on any edge). Eight such cliques
cannot cover l>=1.4999d neighbors. Consequently every vertex is on
exactly nine large cliques, and each L-edge is on exactly one.

Let B be the vertex/large-clique incidence matrix. Then

    B B^T = L+9I.

There are at most 9N/(.156d)<=60d large cliques, by counting incidence.
Consequently E=ker(L+9I) has dimension >=N-60d. E is orthogonal
to the all-ones vector and A-invariant, and A^2=(d+8)I on E.
On E, equation (2) reads

    81 I=(l-2-9(b-1))I+(t-2)A.

If t!=2, A is scalar on E, necessarily with value +sqrt(d+8) or
-sqrt(d+8). Then its trace on E has absolute value
>= (N-60d)sqrt(d+8)>60d^2, whereas the complement has dimension
<=60d and all original eigenvalues have magnitude <=d. This
contradicts tr(A)=0. Therefore t=2.

## Exact arithmetic contradiction

With t=mu=2, (2) becomes a strongly regular leave identity. On E
and on the all-ones vector, respectively,

    81=l-2-9(b-1),  l^2=b l+2(N-1).

Eliminating b yields 8l^2+74l=18(N-1). But setting x=d/2-s
in [0,1.5],

    8l^2+74l-18(N-1)=(102-24x)d+8x^2-56x
                       >=66d-84>0.

Contradiction. This excludes the entire exceptional a=-2 quartic
branch with positive triangle count. Combined with the diagonal
condition, it forces uniform triangle-edge degree in every regular
nearest-band witness with at most five distinct adjacency eigenvalues
at d>=10^8.

## Additional conditional zero-slope observation

If a=h=0 in (1), then q_v=q is constant and
F^2=(s+2q)I+bF+lambda A, lambda=-c. The earlier signed quartic
row ledger gives (s+q)b=s^2-s-3q-H with H=tr(AL^2)/N.
For q>0 and d>=10^8 the same bounds give b>=.165d.
On a triangle edge uv, AF_uv=-1, F_uv=-1, and F^2_uv=P^2_uv+1
(the two negative cross-products vanish on any original edge).
Thus lambda>=b+1. Since d lambda=H+q+qb,
(d-q)(b+1)<=H, so d-q<=14sqrt(d).
The zero-slope, zero-intercept branch is therefore either triangle-free
or almost fully triangle-saturated; this observation does not
exclude the latter branch.

## Limitations

The threshold is deliberately conservative. The proof does not
exclude uniform triangle-edge degree for general quartics, six or
more distinct adjacency eigenvalues, irregular original degrees,
or unrestricted Ramsey witnesses. The clique-geometry argument is
mathematical, with eleven scalar auxiliary declarations submitted
to the pinned Lean checker; kernel acceptance must be separately
confirmed. The use of local large cliques is related to classical
Metsch clique geometry; no comprehensive novelty claim is made.
