# Uniform weight plus an arbitrary weighting on an independent set

For the original 16-vertex Vega graph, let U be its uniform probability weighting
and let y be any probability weighting supported on any independent set. For
every 0 ≤ t ≤ 1, the least unordered edge energy m of a half satisfies

    m(t U + (1-t)y) ≤ 7/361 < 1/50.

The region comprises 30 closed simplexes obtained by adjoining U to the 30
maximal independent faces. They contain all 442 nonempty independent supports.
Every distribution on a specified support is allowed. On 22 of the 30 maximal
simplexes the stronger bound 1/64 holds; it is attained at U since exhaustive
enumeration of its 12,870 extreme halves gives four induced edges. There are
four more simplexes with bound 9/512 and two with bound 1/54.

For an eight-vertex set P, take the physical half
s = (t/16) 1_P + (1-t)y/2. Its coordinates fit the capacity and sum to 1/2.
The y--y contribution vanishes because y is independently supported. If
e(P) counts induced edges, the unordered energy is

    t² e(P)/256 + t(1-t)/32 times the y-weighted sum of deg_P(i).

Average over the mask's registered distribution on eight-vertex sets. If e
is the average edge count and d the largest mean degree at any support
vertex, some physical half has energy at most t² e/256 + t(1-t)d/32.
The replay checks all original adjacency counts and the maximum of every
such quadratic over the closed unit interval using rational arithmetic.
On the two exceptional masks 27136 and 38144, e = 91/19 and d = 28/19;
the upper envelope reaches 7/361 at t = 16/19. This is an upper bound
for the true physical minimum. On each of the 22 strongest simplexes the
uniform point gives the matching 1/64 lower bound.

The result also has a 15-dimensional neighborhood. For any two normalized
weightings x,w, trim an optimal half for x to its w capacities and distribute
its removed mass M within the unused w capacities. Then M ≤ ||x-w||_1/2.
During the straight-line change from the trimmed half to the refilled half,
each partial derivative of unordered edge energy is a neighbor sum at most
1/2. Trimming only decreases energy. Therefore m(w) ≤ m(x) + ||x-w||_1/4.
The closed L1 neighborhood of radius 22/9025 around the 30 simplexes has
m(w) ≤ 1/50; every point at a strictly smaller distance has m(w) < 1/50.

For a direct coordinate test, put b = min_i w_i and h_i = w_i-b. If the
total h mass outside some independent set is at most 11/9025, move that
excess to any one member of the independent set. The new weighting is in a
certified simplex and the L1 distance is at most 22/9025.

Run `python verify_independent_excess.py` in this directory using the registered
`six-cuts-and-folds.json` and `independent-excess.json`.

## Arbitrary full-support weighting with enough independent residual mass

Let b be the smallest coordinate of an arbitrary normalized original weighting
w. A sufficient condition for the same 7/361 bound is the existence of an
independent set I with

    w(I) + (8 - |I|) b ≥ 1/2.

For b=1/16 use U. Otherwise set t=16b and y=(w-tU)/(1-t). The condition
is exactly y(I)≥1/2. There is a true half r of y supported in I: take
r(i)=y(i)/(2 y(I)) on I and zero elsewhere. Use the independent probability
distribution 2r in the cut-degree computation and the feasible half
(t/16)1_P+(1-t)r at w. Its cost is precisely the quadratic used above.
Thus every residual weighting on a bipartite subgraph, with arbitrary
masses in either color class, satisfies the bound. The maximal independent
sets tested have sizes four (two), five (24), and six (four).

## The sharp bound on the independent simplexes

For a residual probability y supported on an independent set, the uniform
weight is the unique global maximizer on the entire union of these simplexes:

    m(t U + (1-t)y) ≤ (2t-t²)/64.

To construct the half, order all coordinates of y within any containing
maximal independent set from largest to smallest. The ordered region is the
simplex whose vertices are the uniform distributions on its nonempty nested
initial segments. At each of these corners take a half r by greedily taking
mass on the vertices of lowest degree into a chosen eight-set P. For each
of the 5,808 possible orders the exhaustive integer test finds one P with
four internal original edges for which every one of these nested corner
halves has total P-neighbor-degree weight at most 1/2. Interpolate the
halves with the barycentric coefficients of y on the order simplex.
The resulting r fits y, has mass 1/2, is independently supported, and
satisfies the same linear degree bound.

Now s=(t/16)1_P+(1-t)r fits the physical weighting. Its energy is at most
4t²/256 + t(1-t)/32 = (2t−t²)/64. The 12,870 extreme uniform halves are
exactly the eight-vertex sets, of which 27 minimize the number of edges at
four. The minimum at U can be taken at an extreme half: along a mass-preserving
transfer between two partially occupied vertices, the edge-energy curvature
is zero or negative, so one endpoint has no larger energy. This also proves
strict improvement over 1/64 at every t<1. The 7/361 result above still
applies under the more general independent residual-mass condition.
Run `python verify_independent_sharp.py` to reconstruct every chosen cut.
