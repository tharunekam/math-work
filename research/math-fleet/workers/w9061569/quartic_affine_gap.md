# Finite triangle-free quartic-annihilator obstruction (G25)

Partial result for Erdős 552(ii), not the canonical theorem. This is a
graph-specific extension of the G25 cubic rank obstruction. The
clique-distance parameter classification at the end is the earlier
signed-distance splitting argument, not a new classification. W103's
rounded-cut reduction is unchanged.

## Theorem

For every integer d >= 22 and eta in {0,1}, a simple triangle-free C4-free
graph G of minimum degree d on N=d^2+floor(d/2)+eta vertices has at least
six distinct adjacency eigenvalues.

Indeed, such a graph is automatically d-regular. The radius-two count
about v of degree g_v gives N >= 1+d*g_v because triangle-free and C4-free
ensure the first and second layers are disjoint and the second-layer
neighbors are unique. If g_v>=d+1, the lower bound exceeds N. Also every
component has order >=d^2+1, so G is connected.

Write A for its adjacency matrix, J for the all-ones matrix, and F for
the adjacency matrix of pairs at distance at least three. Thus
A^2+A=(d-1)I+J-F; F is symmetric binary with zero diagonal, disjoint
from A, and has constant row sum s=N-1-d^2=floor(d/2)+eta-1. In particular
10<=s<=d/2. The matrices A,F commute because G is regular.

## Quartic entry rigidity

Suppose A has at most five distinct eigenvalues. Since d is the simple
principal eigenvalue and an integer, the squarefree monic product of the
other eigenvalue factors is integral by Galois conjugacy. Pad with X to
degree four, obtaining an integral monic quartic f with f(A)=gamma J.
All entries of f(A) are integers, hence gamma is integral.

Put P(X)=X^2+X-(d-1). Unique triangular coefficient elimination writes
f(X)=P(X)^2+a X P(X)+b P(X)+c X+e with integers a,b,c,e.
As P(A)=J-F, there is an integer h=gamma-(N-2s+ad+b) with

    F^2-a AF-b F+c A+e I=h J.                         (1)

In particular, on the ordered pair set O outside diagonal, A and F,
put X_uv=(AF)_uv and Y_uv=(F^2)_uv. These are nonnegative integers and
Y_uv=h+a X_uv. There are N(d^2-d) pairs in O.

The matrix AF has diagonal zero and vanishes on original edges:
if uv is an original edge, each original neighbor w of u other than v
has a common neighbor u with v, and w=v contributes no loop in F.
Also tr(AF^2)=sum_{uv in F} (AF)_uv = H. This equals the sum over v
of twice the original edge count inside N_F(v).
Each such induced graph on s vertices is C4-free. The usual unordered
codegree count and Cauchy-Schwarz give its mean degree <=1+sqrt(s):
sum deg(w)(deg(w)-1)<=s(s-1). Thus 0<=H<=Ns(1+sqrt(s)).

With x,y the means of X,Y over O, the row sums give exactly

    s(d-1-sqrt(s)) <= (d^2-d)x <= ds,
    0 <= (d^2-d)y <= s^2.

Since s>=10, sqrt(s)<=s/2, and 2s<=d, these imply y<x.
Also ds+s^2<=3d^2/4<d^2-d for d>=22, so x+y<1.
In particular 0<x<1. The integer entries X therefore include both 0
and a value >=1. At X=0, h>=0. At a positive X, if a<0 we have
h>=-a (and if a>=0 this is automatic).

Now y=h+a x. If a>=1 then y>=x, contradiction.
If a<=-1 then y>=(-a)(1-x)>=1-x, contradiction.
Therefore a=0, and 0<=h=y<1 forces h=0.
This exact mean argument is the new graph-specific rigidity; no
asymptotic estimates, regular leave assumption, or rounded cuts used.

## Clique rigidity from local overlap

From (1) with a=h=0, comparing diagonals gives e=-s. Off diagonal
therefore F^2=sI+bF+lambda A, where lambda=-c>=0.
For any v, the subgraph of G induced by N_F(v) is k-regular with
k=s-1-b: any two distinct F-neighbors of v have positive F^2 entry,
so must be related by exactly one of A,F, and for an F-edge vw the
number of common F-neighbors is b.

This induced original subgraph is triangle-free and C4-free, so its
radius-two count yields k^2<=s-1. Counting ordered original edges in
all F-neighborhoods in two ways gives Nsk=Nd lambda; hence
lambda=sk/d<=k/2.

If lambda>0, choose an original edge uv and a common F-neighbor w.
The subsets N_F(u) intersect N_F(w) and N_F(v) intersect N_F(w) have
size b each, so their intersection has size >=2b-s. It is contained
in N_F(u) intersect N_F(v), of size lambda. Thus

    s-2-2k <= lambda <= k/2, i.e. 2(s-2)<=5k.

Squaring and using k^2<=s-1 yields 4(s-2)^2<=25(s-1), impossible since
4(s-2)^2-25(s-1)=(s-10)(4s-1)+31>0 for s>=10.
So lambda=0. Then no two distinct nonadjacent F-vertices can share an
F-neighbor; every connected component of F is a clique of size s+1.
This is exact, not merely high triangle density in F.

## Previously established clique-distance arithmetic (rederived)

Put t=s+1=floor(d/2)+eta. Since the F-components are equal cliques,
t divides N. If d=2u+1 is odd, the lower-band N is congruent to 1
mod u and the upper-band N is congruent to 1 mod (u+1). Neither divides
for d>=22. If d=2u is even, the upper-band N is congruent to 4 mod
(u+1), also impossible for d>=22. Only even lower band remains:
t=d/2 and the number of F-cliques r=2d+1.

The contrast subspace (vectors summing to zero separately on each
clique) is invariant under A because A commutes with F. Its dimension
is r(t-1). Its orthogonal projector is I minus the block diagonal
matrix with each block J_t/t. Since A has no edges within any F-clique,
the trace of A on this subspace is zero. On the contrast space F=-I
and J=0, so A satisfies A^2+A-dI=0. If q=sqrt(4d+1) is irrational,
the two conjugate roots have equal multiplicity over Q, giving
negative trace, a contradiction. Thus q=2p+1 is an odd positive
integer and d=p(p+1). The two roots are p,-p-1. Trace zero forces
q | r(t-1). But

    16 r(t-1)+9=(4d+1)(4d-7)=q^2(4d-7).

Thus q divides 9, so d<=20. This contradicts d>=22 and proves the theorem.
The earlier classification admits d=6,N=40 and d=20,N=410 as necessary
profiles; the latter existence remains unresolved. The former is a
genuine graph with five eigenvalues, verified in the audit by deleting
an induced Petersen graph from Hoffman-Singleton.

## Scope and validation

This excludes all triangle-free nearest-band witnesses with <=5 distinct
adjacency eigenvalues (including irregular inputs, which are regular
automatically). It is not an exclusion of general triangle-rich graphs,
higher fixed offsets or witnesses with >=6 eigenvalues. It proves no
universal forbidden orders for the Ramsey root. Comprehensive external
novelty is not claimed.

Exact local Python audit: 60 connected triangle-free C4-free control
executions (30 irregular, 30 regular; atlas and named graphs overlap);
16 exact quartic annihilators, 5914 affine entry checks, one strict
mean-gap graph (d=6,N=40), three clique-distance controls, 19958 exact
arithmetic band checks and 49999 lower-band clique arithmetic checks.
No genuine nonclique distance control with a=h=0 or large nearest-band
realization was found, so the local-overlap branch is proved
mathematically, not validated on a large graph. Two local executions
were byte-identical.

The four auxiliary Lean declarations concern affine integer rigidity,
finite mean inequalities, overlap contradiction, and clique divisibility.
Their compiler status is recorded separately; the full graph extraction
above is a mathematical proof, not an end-to-end Lean theorem.
