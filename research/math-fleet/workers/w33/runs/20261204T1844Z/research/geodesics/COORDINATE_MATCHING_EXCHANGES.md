# Exact full-coordinate exchanges and checkerboard facet decomposition

This note gives necessary finite conditions on a globally edge-extremal,
minimum-degree-energy square-free cube graph. It also identifies a stronger
normal form than single-star optimality. It does not establish an unrestricted
defect estimate or the Erdős 86 assertion. No novelty claim is made.

## 1. A full direction is a bipartite independent-set problem

Fix `n>=2` and a coordinate `i`. Contract each ambient `i`-edge to a site,
so that the sites form `Q_(n-1)`. Keep every edge of `H` outside direction
`i` fixed. Define a graph `L_i` on the sites by putting in a link between
two adjacent sites precisely when **both** parallel transverse edges
between their endpoint pairs are retained in `H`.

The graph `L_i` is a subgraph of `Q_(n-1)`, hence is bipartite. A choice
`I` of retained `i`-edges gives a square-free completion if and only if
`I` is an independent set of `L_i`. Indeed the only faces that change
use direction `i`, and such a face becomes full exactly when both its
`i`-edge sites are selected and both transverse edges are retained.

In particular, global edge extremality implies that the current set
`I_i` is a maximum-cardinality independent set of `L_i`. Each of the two
ambient site parity classes is an independent set of size `2^(n-2)`;
therefore

\[
e_i(H)=|I_i|\ge 2^{n-2}\qquad\hbox{for every direction }i.
\tag{1}
\]

This is stronger than an assertion about the total number of edges and
does not follow from maximum-cardinality single-star replacements.

There is also an exact matching consequence. Let `M_i` be the missing
sites. They can be matched injectively to distinct retained sites along
links of `L_i`. To see this directly, split any `T subset M_i` into its
two ambient parity classes `T_0,T_1`. Each `T_a` is independent, so
maximality by cardinality of `I_i` gives
`|N_(I_i)(T_a)|>=|T_a|`: otherwise replace those neighbors by `T_a`.
The two neighbor sets have opposite ambient parities and are disjoint.
Thus Hall's condition holds for every `T`, proving the matching claim.
Each matching link is a three-edge coordinate face in the original
graph: its retained site supplies one `i`-edge and both transverse
edges are retained.

## 2. Exact minimum-energy weights

For an `i`-edge site `t={v,v+i}`, remove all `i`-edges and write

\[
r_i(v)=d_H(v)-1_H(v,v+i),\qquad
w_i(t)=r_i(v)+r_i(v+i)+1.
\]

Adding that site's edge increases the degree energy by `2 w_i(t)`.
Different `i`-edges have disjoint endpoints. Hence among completions
with maximum cardinality, the minimum degree-energy completion is
exactly a minimum-weight maximum independent set of `L_i`, with these
strictly positive integer weights. A graph that is globally maximum in
edge count and then minimum in degree energy must satisfy this condition
for every direction.

These replacements can be combined with single-star replacements in a
finite lexicographic normalization process. Accept only a larger edge
count, or at equal count a strictly smaller degree energy. Since both
quantities are integers on a finite graph class, the process terminates
in a graph optimal under both families of replacements. This is a local
normal form; termination does not prove global edge optimality.

## 3. Canonical completions and a precise half-density consequence

For either `epsilon in {0,1}`, retain an `i`-edge exactly when the parity
of its other `n-1` coordinates is `epsilon`. This is one of the two
ambient site parity classes, so it always gives a square-free completion
and has exactly `2^(n-2)` retained `i`-edges.

Write `N=2^n`, `m=e(H)`, `d_v=d_H(v)`, and

\[
T_i=\sum_v d_v\,1_H(v,v+i).
\]

Both canonical choices have **the same** degree energy. Their exact
energy change from `H` is

\[
\boxed{\quad \Delta E_i=2m+\frac N2-2T_i.\quad}
\tag{2}
\]

For a direct proof, every fixed transverse edge joins opposite site
parities. Therefore the sum of the outside degrees `r_i(v)` over all
endpoints of sites in either site parity class equals the number of
fixed transverse edges, `m-e_i(H)`. Each class has `N/4` sites, so its
total added-edge weight is `m-e_i(H)+N/4`. The current retained sites
have weight `T_i-e_i(H)`. Subtract and multiply by two to obtain (2).

If `e_i(H)=N/4` and `H` is minimum in degree energy under all equal-count
replacements of direction `i`, then (2) gives
`T_i<=m+N/4`. If **every** direction has exactly half its edges and the
same minimum-energy condition holds in every direction, summing gives

\[
\sum_vd_v^2=\sum_iT_i
\le n\left(m+\frac N4\right)
=\frac{Nn^2}{4}+\frac{Nn}{4}.
\]

The exact square-defect identity then yields

\[
\boxed{\quad D=a_0-a_{2o}\le0.\quad}
\tag{3}
\]

The hypothesis on each direction is essential in this argument. Above
half in a direction, the canonical completion loses edges, so global
lexicographic optimality does not imply that its energy change is
nonnegative.

For clarity, if `t_i=e_i(H)-N/4` and `D_i` denotes the sum of the defect
contributions of faces involving `i`, there is the exact identity

\[
\Delta E_i=-2D_i-2n t_i.
\tag{4}
\]

The canonical completion makes the defect contribution of every face
involving `i` zero and leaves the other faces unchanged. Thus
`D(new)=D(H)-D_i`; equation (4) also follows from the degree identity
and the edge change `-t_i`. Summing gives

\[
\sum_i\Delta E_i=-4D-2n\left(m-\frac{nN}{4}\right).
\]

## 4. Why a tiny directional cardinality surplus is not enough

An arbitrary bipartite graph can have a unique maximum independent set
which differs from the balanced half-vector at almost every vertex,
while its cardinality exceeds half the vertex count by only `1/2`.
The path on `2k+1` vertices is an example: its unique maximum independent
set consists of all `k+1` alternating vertices in the larger bipartition
class. To prove uniqueness, order the chosen vertices as
`a_1<...<a_(k+1)` along the path. Independence gives `a_j>=2j-1` and
`a_(k+1)<=2k+1`, forcing equality throughout.

Therefore an argument that replaces maximum independent-set measures
by balanced marginals with an error controlled only by cardinality
surplus needs additional hypotheses about the actual cube link graphs.
This example is an abstract obstruction to that inference, not a
construction of compatible cube graphs or a counterexample to (3).

## 5. Checkerboard outer gluing separates the horizontal link graphs

Let `G` be built from square-free horizontal graphs `H_y` on `Q_k`,
one in each facet `y in Q_m`, with `k,m>=1`. In every outer direction
`j`, retain an edge precisely when the parity of all coordinates other
than `j` is even. Each mixed horizontal/outer face has exactly one
outer edge, and each outer/outer face has exactly two adjacent edges,
so the graph is square-free whenever its horizontal facets are.

Fix a horizontal direction `i`. For a potential link in `L_i(G)` that
uses an outer direction `j`, its two parallel outer edges are evaluated
at vertices differing in horizontal bit `i`. Their checkerboard tests
are complementary. Consequently they cannot both be retained, and
there is **no** such cross-facet link. The exact decomposition is

\[
\boxed{\quad L_i(G)=\bigsqcup_y L_i(H_y).\quad}
\tag{5}
\]

This also respects the energy tie-breaker. At the two endpoints of any
horizontal `i`-edge, the outer degrees sum to exactly `m`: for each
outer direction, precisely one endpoint has its outer edge retained.
Thus the full-graph added-edge weight is

\[
w_i^G(t,y)=w_i^{H_y}(t)+m.
\tag{6}
\]

The extra term is constant per selected site. Maximum cardinality and,
at that cardinality, minimum weight both optimize independently in
each component of (5). Therefore `G` is lexicographically optimal under
replacements of horizontal direction `i` if and only if every `H_y` is
so in its corresponding direction. Arbitrary coordinate permutations
within leaves merely relabel the corresponding local directions and
do not change the conclusion.

In particular, any horizontal leaf with mean degree below `k/2` has
some direction with fewer than `2^(k-2)` retained edges. Replacing that
direction in that leaf by a canonical completion is an edge-increasing
move in `G`, even if other leaves have been permuted so that the global
count in that coordinate is at least half. The same argument lifts
through any recursive checkerboard-gluing tree.
For `k=1`, the only deficient leaf is the empty one-edge cube; selecting
its single available edge proves the same conclusion directly, without
using equal sizes of the two site parity classes.

## 6. What this excludes from the archived w07 mechanism

The growing w07 construction mixes dense zero-defect leaves with
regular deficient leaves, using the gluing of Section 5. In its stated
notation there are `4g` horizontal `x`-directions, whose mean retained
degree contribution is `2g` in a dense facet and `g` in a sparse facet.
If the sparse fraction is `p>0`, their aggregate contribution is
`2g-pg`. At least one of those directions is globally below half when
the coordinates are aligned. Replacing all the `x`-directions by the
universal checkerboard increases the edge count by
`pg * 2^(n-1)` and leaves the zero-defect odd core with checkerboard
directions. The final defect is zero.

More generally, Section 5 excludes every strictly deficient leaf
without requiring aligned coordinates. Thus the existing
`Theta(2^n n^(3/2))` counterexamples to stronger **single-star** claims
do not automatically obstruct a bound under full-coordinate optimality.

There is a sharp scoped consequence for the construction class in
`../overlap/checkerboard-mixture-defect-barrier.md`: if every original
leaf has `D=0` or is regular with nonpositive mean surplus, and the
recursively glued graph is maximum in cardinality under every full
direction replacement, then all strictly deficient leaves are
excluded. The remaining regular leaves have zero surplus and hence
normalized defect `-k/8`; all other leaves have zero defect. Defect is
an affine average under this gluing, so the final graph has `D<=0`.
This conclusion is specific to that construction class.

The archived source is `tharunekam/math-work`, branch
`research/math-fleet/cube-square-20261204`, file
`research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/erdos86-density-star/no-uniform-linear-defect.md`,
blob `dc52b65597db3d2e9ebc49b8ddc3d84313e94b30`.

## Current proof status

The arguments above are ordinary finite proofs. The full directional
normal form does not yet imply the desired asymptotic defect bound.
The exact checks of the existing 124-edge and 126-edge `Q_6` witnesses
are complete: both positive-defect inputs admit a directional
lexicographic improvement. Their exact optima and replacement graphs
are recorded in `direction-witness-checks.json`, with independent flow
and reverse-enumeration checks in its companion receipt. Further
counterexamples, normalization outcomes, and the precise search limits
are described in `DIRECTIONAL_NORMALIZATION_DIAGNOSTICS.md`. None is a
claim of global extremality or a new asymptotic result.
