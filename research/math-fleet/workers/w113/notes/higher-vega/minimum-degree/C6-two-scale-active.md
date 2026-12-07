# An active-diagonal family with exact maximum 1/54, outside circular and strict-degree hosts

Use the nine-class notation of C6-boundary-half.md. Suppose only A_0–B_0
is active and has an edge, t_0=1/6, t_1=t_2=e, and the A_0 and B_0
parts each have mass at least e isolated from the local diagonal. Take
p=1/6−e>0. If X_1–X_2 contains an edge, the graph maps, preserving
its masses, to the explicit 14-site family below. Each member of this
family has a true original half with

    M ≤ 1/54 − (3/2)(p−1/9)² − p |z−p/2|,

where 0≤z≤p is the intersection of the two physical partitions of X_0.
The maximum 1/54 is attained by an 18-vertex maximal triangle-free
6-regular graph. This example is 4-chromatic and has fractional chromatic
number 3. If X_1–X_2 is empty and s≤1/4, the earlier independent-side
fill gives M≤1/72 instead.

## Forcing the two exact partitions

The internal class masses are x_0=2p and x_1=x_2=p. For an A_0–B_0 edge,
the two local outer degrees sum to at least x_0 by disjointness of
the endpoints' X_0 neighborhoods and each endpoint's required local
degree. Neither individual degree can exceed 1/6−e=p because the
opposite side has at least e isolated mass. Both degrees therefore
equal p, and the local diagonal is a complete bipartite graph on two
nonisolated parts of mass p, with isolated mass exactly e on each side.
Indeed, every nonisolated vertex is incident to an edge and hence has
full mass p of neighbors. The X_0 neighborhoods of an active pair are
disjoint and each has mass at least x_0−p=p. They therefore partition
X_0 into equal halves. Vertices of the same active outer side have
identical X_0 neighborhoods by completeness to the opposite active
side. Each isolated outer vertex must see all X_0 by its degree floor.

For any X_1–X_2 edge, its endpoint degrees into X_0 are at least
t_0−t_1 and t_0−t_2, both equal to p. They must each equal p and
the disjoint neighborhoods partition X_0. Equality also forces each
endpoint complete to the opposite X class, as in the proof of the
D=1/3−2t_0 bound in C6-one-active-quadrants.md. Thus X_1–X_2 is
complete and defines a second partition into two sets of mass p.
The quadrants of the two partitions have masses z,p−z,p−z,z.

The six smaller outer types (the two isolated parts plus all four
inactive outer classes) have mass e apiece and map to a six-cycle
in the original order A_0,A_1,A_2,B_0,B_1,B_2, with edges
A_i–B_j for i≠j. The remaining eight sites are the two nonisolated
outer parts, X_1,X_2 and the four quadrants. They have the exact
Wagner boundary template in C6-one-active-quadrants.md: two disjoint
outer edges on four sites of mass p and the four independent quadrants
seeing their corresponding endpoints. The physical graph is bounded
by the complete template with the matching two-landmark incidences
from each of these eight sites. In a maximal graph all off-diagonal
outer pairs are complete, and the template represents the actual fibers.

## A half that fits the original rows

The exact eight-site optimum, at total selected mass 3p, is
p min(z,p−z). Both of its explicit attaining policies may be chosen
to include all of the nonisolated B_0 site and none of the nonisolated
A_0 site (full-set masks 22 and 26, pivot 5 in the companion
eight-site verifier). Add the three B-type small outer sites. They
form an independent set of total mass 3e. The selected nonisolated B_0
has no neighbors among these three. Every other selected eight-site unit
lies in an X phase and therefore has at most one selected incident small
site, of mass e. The added cross energy is at most 2pe. The final mass is
3(p+e)=1/2, and completing the square in p min(z,p−z)+2pe gives the
displayed bound.

## The ordinary extremizer and its genuine obstructions

At e=1/18, p=1/9, z=1/18, expand the four mass-p sites to pairs of
twins and leave the ten others as single vertices. The literal graph
has 18 vertices, all of degree six. The original six small vertices
form a cycle and every physical vertex meets exactly two of them.
The graph is triangle-free and every nonedge has a common neighbor.
The verifier checks every one of the 48,620 ordinary nine-vertex
sets. Its minimum is six edges, attained by exactly 40 such sets.
The fractional minimum is identical because mass transfers reduce
to one possible pivot, and integer total and integer physical capacities
make that pivot integral. Thus 6/18²=1/54 is sharp. The separate
two-column 18-vertex maximizer from C6-two-column-exact.md instead has
52 minimizing sets; these graphs are nonisomorphic.

The maximum independent set has six vertices (20 sets). Normalized
uniform weights give a fractional chromatic lower bound 18/6=3, and
the six landmark neighborhoods each assigned coefficient 1/2 give a
fractional coloring of total weight 3. Every homomorphism target
admitting a weighting of minimum degree strictly greater than 1/3 has
fractional chromatic number strictly below 3, by sampling its weighted
vertex neighborhoods. The 18-vertex example therefore cannot map to
any such target.

The quotient also contains an induced Mycielski construction on a
pentagon. In the verifier's indexing the core pentagon is (2,3,13,8,12),
its shadows in that order are (10,9,7,0,6), and its apex is 1.
All induced edge/nonedge comparisons are checked. In any hypothetical
3-coloring, no shadow receives the apex color. Recolor each original
pentagon vertex of that color with the color of its shadow; adjacency
of each shadow to its original's two neighbors makes this a 2-coloring
of the pentagon. The contradiction proves the chromatic lower bound four;
a proper 4-coloring is included in the receipt. In particular this graph
cannot map to any of the 3-colorable ordered circular hosts.

## Small admissible orders in the low-s one-active branch

At n divisible by three, a genuine finite six-landmark graph has at least
one isolated diagonal vertex in each active outer part (the two original
landmarks themselves), so the upper degree t_0−1/n at each endpoint forces
2t_0≥1/3−J+2/n. The two inactive masses are each at least 1/n. Subject to
s≤1/4, t_0≤1/6 and these constraints, the only integral orders n≤32
outside the previous simple inequalities J≤11/375 and J≥7/75 are
(n,nt_0,nt_1,nt_2)=(24,4,1,1) and (30,5,1,1), up to the exchange
of 1,2. In both, e=1/n, so the original two isolated landmarks give
exactly the hypotheses of this theorem. For n not divisible by three,
an integral degree at least n/3 already exceeds n/3.
