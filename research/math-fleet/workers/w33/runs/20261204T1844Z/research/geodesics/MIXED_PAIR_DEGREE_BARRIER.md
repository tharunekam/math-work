# A mixed-pair degree barrier beyond a radius-two relaxation

## Status

This is an ordinary finite combinatorial proof, with an independent small
exhaustive checker. It is not a solution of Erdős 86, and no literature
novelty is asserted. It explains why the regular radius-two configuration
identified by the parallel upstream-audit worker cannot extend with the same
minimum degree to the next layer. The direct proof does not need tournament
regularity or the earlier sharp three-layer path bound.

## Complete cross-arm theorem

Write the vertices of an n-cube as subsets of [n], with distinguished root
the empty set. Partition the coordinate set into two nonempty parts I and M,
of sizes a and b. Suppose H is a square-free cube subgraph and both edges

    {i} -- {i,z},     {z} -- {i,z}

are retained for every i in I and z in M. These are the two incoming edges
of every mixed pair vertex {i,z}. No assumption on the root edges or on the
edges within either part is used, beyond consistency with square-freeness.

Then

    sum_{i in I, z in M} deg_H({i,z}) <= ab(n+2)/2.          (1)

In particular, some mixed pair vertex has total degree at most
floor((n+2)/2).

To prove this, fix z in M and a pair i,j in I. The two cross-arm edges
from {z} to {i,z} and {j,z} are retained. Therefore at most one of the
two terminal edges from those mixed pairs to {i,j,z} is retained.
Summing over these triples bounds the outgoing edges from mixed pairs
which add a coordinate of I by b*binom(a,2). Similarly, the outgoing
edges adding a coordinate of M number at most a*binom(b,2). Every outgoing
edge from a mixed pair appears in exactly one of these two sums. Thus

    sum mixed outgoing degrees
        <= b*binom(a,2) + a*binom(b,2)
         = ab(n-2)/2.

Each mixed pair has exactly two retained incoming edges. Adding 2ab proves
(1). The bound concerns its full graph degree: a rank-two cube vertex has
only those two lower neighbors and its rank-three upper neighbors.

If I and M are disjoint but do not cover all coordinates, the same proof
gives the general bound

    average mixed degree <= n+1-(a+b)/2.                   (2)

Indeed each mixed pair has at most n-a-b additional outgoing edges in the
other directions. Formula (1) is (2) when a+b=n.

## Exact stability inequality when some cross arms are missing

Continue with I disjoint union M=[n], but allow missing cross arms.
For i in I let k_i be the number of retained edges from {i} to its b
mixed pair neighbors; for z in M let l_z be the number of retained edges
from {z} to its a mixed pair neighbors. Set

    e_i=b-k_i,       f_z=a-l_z.

Then the exact upper bound obtainable from these square constraints is

    sum mixed degrees
      <= ab(n-2) + sum_i [k_i-binom(k_i,2)]
                    + sum_z [l_z-binom(l_z,2)]              (3)
       = ab(n+2)/2
         + sum_i [(b-2)e_i-binom(e_i,2)]
         + sum_z [(a-2)f_z-binom(f_z,2)].                   (4)

For a fixed z and each pair i,j in I, there are two possible terminal
edges from mixed pairs. At most one is retained if both lower cross arms
are retained, and at most two otherwise. Hence their total is at most
2*binom(a,2)-binom(l_z,2). Sum this statement over z and its symmetric
version over i, then add the sum of retained incoming edges
sum_i k_i+sum_z l_z. This is (3). Expanding

    (D-e)-binom(D-e,2)
      = D-binom(D,2) + (D-2)e-binom(e,2)

proves (4), including parts of size one or two. No nonnegative-error
assumption is imposed on the displayed terms; some are negative.

For example, when a,b>=2, putting E=sum_i e_i+sum_z f_z gives the weaker
but simple consequence

    minimum mixed degree
      <= (n+2)/2 + (max(a,b)-2)E/(ab).                     (5)

For parts proportional to n, a minimum degree at least (1/2+epsilon)n
therefore requires a positive proportion of the cross arms to be missing,
apart from the explicit finite-dimensional additive 1. This conclusion
depends on having a large near-complete cross-arm pattern; no argument here
produces that pattern in an arbitrary dense square-free graph.

The sum bound (3) is sharp for every prescribed set of cross arms.
Retain root edges only in I, retain the prescribed cross arms, and retain
no edges from singletons to pairs within one part. For each IIM or IMM
triple, keep one of its two mixed-source terminal edges if both lower
cross arms are retained, and keep both otherwise. Omit the terminal edge
from its unmixed pair, all terminal edges of unmixed triples, and all
higher edges. Each possible square is either a root square, where one
root or pair edge is absent, or a square above a singleton, where the
chosen terminal rule prevents completion. Distinct triples have disjoint
terminal edges, so these choices attain all of the local bounds together.

In the complete-arm case, when a and b are odd, one can additionally make
every mixed pair attain the same degree (n+2)/2: for each z use a regular
tournament on I to choose its IIM terminal edges, and for each i use a
regular tournament on M to choose its IMM terminal edges. Each mixed pair
then has outgoing degree (a-1)/2+(b-1)/2. Thus even pointwise improvement
of (1) is unavailable without more information.

## A moment inequality for selected complete cross pairs

The parallel upstream-audit worker supplied the following complementary
form, useful when only some mixed vertices have both incoming arms.
Let F be any bipartite graph on I disjoint union M such that every pair
iz in E(F) has both incoming cube edges retained. Write E=|E(F)|, and
write g_i and f_z for the two sets of bipartite degrees. Then

    sum_{iz in E(F)} deg_H({i,z})
       <= nE - sum_i binom(g_i,2) - sum_z binom(f_z,2).     (7)

Indeed, start with the (n-2)E possible outgoing edges from these pair
vertices. Each wedge of F identifies two of those edges ending at the
same triple. They cannot both survive, since their shared singleton has
both incoming arms retained. A triple contains at most two F edges,
because F is bipartite; thus these savings are disjoint and subtract
exactly the displayed wedge count. Add the 2E incoming edges.

If every selected pair vertex has degree at least s, (7) gives

    sum_i binom(g_i,2)+sum_z binom(f_z,2) <= (n-s)E.        (8)

For E>0, Cauchy applied separately to the two sides yields

    sum binom(degree,2) >= nE^2/(2ab)-E,

so

    E <= 2ab(n-s+1)/n.                                    (9)

For E=0 the same conclusion is immediate whenever 0<=s<=n, which is
the only relevant range for cube degrees. Taking F complete recovers
s<=(n+2)/2. Bound (8) retains more information than the Cauchy corollary:
irregular bipartite degrees make its left-hand side larger.

Root independently identified the parent identity for a general link K
on the directions, with ij in E(K) when the pair vertex has both
incoming edges. Then

    sum_{ij in E(K)} deg_H({i,j})
       <= n e(K) - sum_i binom(deg_K(i),2) + triangles(K). (10)

Every triple containing one, two, or three K edges contributes at most
one retained outgoing edge from its selected pair vertices. Inclusion-
exclusion counts these triples as
(n-2)e(K)-sum_i binom(deg_K(i),2)+triangles(K), and adding 2e(K)
proves (10). The bipartite form (7) has no triangle term. These are finite
link constraints; no new bound for the unrestricted density problem is
claimed here.

## Application to the regular radius-two example

The parallel worker's exact family has

    d=2r+1,    n=3r+1,    |I|=d,    |M|=r.

The root edges are precisely I. On I the retained away-edges form a regular
tournament. Across I and M all away-edges in both directions are retained;
within M none are retained. The root and every singleton have degree d,
and the radius-two graph is square-free.

If it extended to a square-free full graph with degree at least d at every
mixed pair vertex, (1) would force

    2r+1 <= (3r+3)/2,

or r<=1. Thus for every odd d>=5 this radius-two configuration cannot
extend with minimum degree d even on its mixed rank-two vertices. More
quantitatively, the sum of their degree deficits relative to d is at least

    sum_{i,z} [d-deg_H({i,z})] >= d*r*(r-1)/2.             (6)

Some summands can be negative; this is an exact signed-sum inequality.
The total of positive deficits is consequently at least the same value.
It equals the minimum transitive-triple count T(d) of a d-vertex regular
tournament, but the direct proof of (6) does not use that coincidence.

## Cross-check through the sharp three-layer path count

For comparison, the earlier note `THREE_LAYER_LEMMA.md` proves

    P3 <= d*binom(n-1,2)-T(d),
    T(2r+1)=(2r+1)r(r-1)/2.

Assume, more strongly, that all rank-two vertices reached by a retained
root path have degree at least d. Each II pair has one retained incoming
edge and one retained root path; each IM pair has two retained incoming
edges but again exactly one retained root path. Therefore

    P3 >= binom(d,2)(d-1)+dr(d-2)=dr(4r-1),

which equals the sharp upper bound. Equality forces every reached pair to
have degree exactly d, every all-open transitive triple to have two paths,
every all-open cyclic triple three paths, and every IIM triple two paths.

For an IIM triple with root tournament arc i->j and closed direction z,
write x,y,w for the terminal edges from ij, iz, jz. Squares above i and z
give x+y<=1 and y+w<=1. Since all three pair vertices have one retained
root path, equality requires x+y+w=2, forcing x=w=1 and y=0. Hence every
II pair has all r extensions into M retained. Its remaining outgoing
budget is r extensions into I, so the total number of AAA terminal edges
must be d*r^2.

But equality on the AAA triples forces exactly

    3*binom(d,3)-T(d)=dr(3r-1)/2

such terminal edges. The discrepancy is dr(r-1)/2, strictly positive for
r>=2. This alternative proof checks agreement with the earlier path
calculation. The direct mixed-pair proof is stronger because it assumes
no degree bound on II pairs and no regular tournament on I.

## Independent finite checks

`check_mixed_pair_barrier.py` enumerates all 65,536 assignments of the
eight cross arms and eight mixed-source terminal edges for a 2+2
partition, checking (3), (7), and the moment Cauchy bound whenever all four
relevant squares are absent. There are 50,625 valid assignments.
It also constructs equality witnesses for every cross-arm assignment for
positive part sizes with a+b<=5 and ab<=6, then checks every face of the
resulting cube and the exact mixed-degree sum, for 9,124 witnesses.
Separately it enumerates all 4,096 subgraphs of Q3 and checks (10) for all
2,902 square-free ones. Finally it checks the regular-family deficit
arithmetic for 1<=r<=100.

The checker uses only Python's standard library. Its JSON receipt records
counts, the exact command, and a hash of the assertions' result payload.
These finite checks support the proof and do not replace its unrestricted
counting argument. There is no Lean formalization of this general lemma yet.
