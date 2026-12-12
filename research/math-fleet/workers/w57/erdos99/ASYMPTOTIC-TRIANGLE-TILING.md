# Asymptotically full disjoint almost-unit triangles at relaxed tolerance

2026-12-12. Written corollary of BULK-CRYSTALLIZATION.md (commit
2fa3e97a89fb4ebcfaf7cb3bfee79122a13edbe0). No Lean acceptance.
This is a density/tolerance tradeoff, not a replacement for the pinned
fixed 8/D tolerance n/14 theorem.

## Theorem

For any function delta=delta(D)>0 with delta->0 and D*delta->infinity,
every original diameter-minimizing one-separated packing of diameter D
has a vertex-disjoint family of triangles with ALL three side lengths
in [1,1+delta], covering (1-o(1))n original sites. Thus the family
has (1/3-o(1))n members. All little-oh estimates are uniform in the
optimizer of the specified diameter.

If the original optimizer is triangle-free at exact unit distance,
select a nonunit edge from each member. This gives a matching of
(1/3-o(1))n nonunit original edges of length <=1+delta, simultaneously
excluding every rational squared-distance denominator
q < 1/(2delta+delta^2). Neither exact equality nor existence of such a
triangle-free optimizer is asserted.

## Proof

Use the periodic completion, original sites, and local energy E_x
from BULK-CRYSTALLIZATION. Choose integer R>=4, epsilon<=1/10,
and call a root good when B(x,4R+10) contains only original sites
and E_x <= min(epsilon/(100(R+1)), 2delta).
The earlier double-counting proof gives the following quantitative
number of nongood original sites:

    B <= O(D R^3/epsilon + D R^2/delta)

with absolute constants, when 4R+10<=D. Indeed reciprocal of the
minimum threshold is the maximum of the two reciprocals, bounded
by their sum. Boundary and nonoriginal-site exclusions are as in
that proof. Each good root has its original-coordinate lattice chart
f of radius R in integer |i|+|j|, and every chart edge is a periodic
Delaunay edge of squared gap at most E_x<=2delta. Its length is
therefore at most sqrt(1+2delta)<=1+delta.

Choose, for example,

    R = floor(min((D delta)^(1/4), D^(1/8))),
    epsilon = D^(-1/8).

Eventually R>=4, epsilon<=1/10, 4R+10<=D, and
R^2/(D delta) <= (D delta)^(-1/2) ->0,
R^3/(D epsilon) <= D^(-1/2) ->0. Since n=Omega(D^2), B=o(n).
Other choices giving these two limits are equally valid.

Tile the plane by half-open squares of side ell=R/10 (eventually ell>4).
Translate this square grid so that at most 8n/ell original points
lie within distance 2 of any grid line: by averaging the grid phase,
each original point has probability at most 4/ell for each family
of parallel lines, and the union bound proves existence. Denote the
set of such boundary-near originals by Z.

Ignore squares without a good root; every original in such squares
is nongood. In every other square choose one good root x and its
lattice chart, with basis u,v and origin x. Any original y in this
square has |y-x|<=sqrt(2)ell<R/4, so y is among its chart images.

Partition the full coordinate lattice Z^2 into disjoint triples
{p,p+(1,0),p+(0,1)} for p=(i,j) satisfying i+2j=0 mod 3.
This is an exact partition: a label of residue 1 subtracts (1,0),
one of residue 2 subtracts (0,1), and a residue 0 label is the anchor.
Each triple is a unit equilateral ideal triangle (basis angle 60deg).

For each chart label of an original y in the square but not Z,
the other labels of its unique triple lie in the chart domain.
Indeed their ideal physical displacement from x is at most
sqrt(2)ell+epsilon+1, so their |i|+|j| norm is at most
2(sqrt(2)ell+epsilon+1)<=R for R>=4.
Their original images have distance <=1+2epsilon<2 from y,
and hence are in the same square. Include the images of ALL ideal
triples whose labels are in the chart and whose images lie in the
square. By injectivity, these triangles are pairwise vertex-disjoint.
All three edges are chart edges of length in [1,1+delta].
All originals in the square outside Z are covered. Triangles in
different half-open squares cannot share vertices.

Thus at least n-B-|Z| original vertices are covered, giving the
explicit asymptotic lower estimate

    t >= (n - O(D R^3/epsilon + D R^2/delta) - 80 n/R)/3.

The upper bound t<=n/3 is automatic. For the arithmetic assertion,
if an edge has length strictly greater than 1 and squared length
p/q with positive integers p,q, its squared gap is >=1/q but
<=2delta+delta^2. This proves the denominator exclusion for each
chosen edge. QED.

## Comparison and limitation

For instance delta=log(D)/D gives nearly n/3 disjoint original
triangles, and the corresponding nonunit matching would exclude
denominators below (1-o(1))D/(2 log D). The already pinned n/14
and n/19 results have a sharper tolerance 8/D, and the arithmetic
matching at that tolerance excludes denominators of order D.
The present proof does not give an asymptotically full packing of
triangles at a fixed multiple of 1/D: its energy/Markov bound
needs D delta->infinity. A uniform lower gap, or another use of
true optimality beyond the O(D) edge energy, is still necessary
to force any exact triangle. The unrestricted root stays open.
