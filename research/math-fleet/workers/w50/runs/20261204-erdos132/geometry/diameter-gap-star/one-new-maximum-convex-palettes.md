# A minimal convex chord palette cannot acquire just one new, larger distance

Let C be a strictly convex set of m≥8 vertices. Write P for its positive distance palette and suppose |P|=floor(m/2). If p is outside C and D>max P, it is impossible that all distances from p to C lie in P∪{D} and that at least one equals D. Moreover at most one point outside C has *all* its distances to C in P. Hence no finite planar extension of C has palette exactly P∪{D}. No multiplicity or diameter graph assumptions are needed.

Fishburn's classification identifies C as a full regular polygon, or an odd regular polygon with one vertex missing. The antecedent clean extension for a punctured odd polygon, and the underlying Fishburn statements, are discussed in [the public unique-diameter note](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_132/unique_diameter_obstruction.md). Normalize its parent circumradius to 1. Every host here possesses a chord of length greater than 1. A central p cannot have a larger exceptional distance; a noncentral p has at most two pinned vertices at each distance. Whenever the ordinary pins repeat, reflection in the line Op swaps their vertices and preserves the entire regular parent polygon. There is a repeated pin for zero, one, or two exceptions since m−2>floor(m/2). Thus p lies on a dihedral symmetry axis, and at most two vertices can have exceptional distance D. The argument with exactly one is provided in [the companion proof](one-exception-convex-palettes.md).

## Comparing consecutive gaps

Write θ for the angle between adjacent vertices. List input projections as cos α with α increasing from 0 to π, orienting the axis in the direction of p. An adjacent difference is 2 sin(θ/2) sin(α+θ/2). The squared distances to p are 1+|p|²−2|p|cos α. Old chord squares have the form 2−2cos(jθ), j=1,...,s. If three successive input angles with step θ match three consecutive old chord ranks, their consecutive gap ratio is the same. With initial gap phases u,v in (0,π), the identity

    sin(u+θ) sin(v) − sin(u) sin(v+θ) = sin(θ) sin(v−u)

forces u=v. Consequently the initial input angle equals the matching old angle and the compared gaps have precisely equal magnitude. Their original scale factor must be |p|=1. In particular three matched rows suffice to rule out a half-step displacement of the inputs. The identities and strict branch are represented in PolygonPaletteWitness.lean.

## Two exceptional diameter spokes

There are two vertices a,b at the exceptional distance D. Reflection in Op exchanges a,b. They are the farthest vertices of C from p.

* Full regular odd k=2s+1. The reflection fixes one vertex f. Orient f at angle zero. If p lies outward from −f, then f is uniquely farthest; hence p lies outward from f. Put c_j=cos(jθ). The farthest pair has level c_s. The s remaining levels c_0,...,c_(s−1) are all present. Their squared distances must use all s old ranks in increasing order. Three successive matches would identify the initial angle 0 with θ, impossible by gap rigidity.

* Full regular even k=2s. A vertex symmetry axis would have a fixed and unique farthest vertex. Therefore the symmetry axis passes through opposite edge midpoints. The s input angles are (j+1/2)θ for 0≤j<s. Losing the farthest pair leaves s−1 distinct ordinary levels. Their images are s−1 of the s increasing chord ranks. Removing one rank divides these surviving ranks into at most two runs. For s≥6 there are at least five surviving ranks, giving three consecutive ones in some run. The triple cannot have the half-step phase of the input. The two smaller s are checked below.

* Odd regular V of size k=2s+1 with v removed. If v is not the unique fixed vertex f, f remains in C, forcing p to lie outward from f as in the full odd case. The farthest available level c_s still occurs even after removing one vertex; because there are two exceptional spokes, neither of its vertices is v. Removing v from any other, nonfixed pair still leaves one vertex at that level. Thus the s ordinary levels c_0,...,c_(s−1) all occur and yield the same contradiction. If v=f, each c_j, 1≤j≤s, has two vertices in C. For positive signed radial coordinate ρ on f's ray, remove farthest pair j=s. The s−1 ordinary input levels are c_1,...,c_(s−1); they match s−1 of the s old ranks. When s≥6 there are three consecutive matches and |ρ|=1. But then p=f itself, and all its distances are ordinary chord lengths, contrary to D. For negative ρ the farthest pair has j=1. List the remaining levels in the reverse order, j=s,...,2: the oriented input angles are π−jθ. Since π=(s+1/2)θ, every input angle is shifted by a half-step from the old ranks. For s≥6 the same three-row argument rules this out.

For s=4,5 the associated full even and fixed-puncture cases have respectively four or five possible output-rank deletions. The adjacent checker `check-small-exception-palettes.mjs` examines all 27 maps in exact integer arithmetic. For an input trace X_i=2 cos α_i and output trace Y_i=2 cos(j_iθ), set P=Y_0−Y_1 and Q=X_0−X_1≠0. Then ρ=P/Q and every matched row must satisfy

    P²−Q²−PQ X_i+Q² Y_i=0.

Compute in Z[ζ_N] in the standard power basis modulo Φ_N for N=16,20 (even host), and 9,11 (puncture). The even-host rows use input exponents 1,3,...,2s−3 and output possibilities 2,4,...,2s in ζ_(4s). The punctured odd rows use input exponents 1,...,s−1 or s,...,2 and output possibilities 1,...,s. Exactly two maps survive over all cases: for each positive puncture delete rank s and take ρ=1. They are the missing original vertex and supply no new diameter. The checker output records both survivors and all four empty cases. These integer computations are independent of Lean's native checker.

## Clean extensions

The full odd polygon has none: its 2s+1 points cannot occupy s pinned distances with at most two vertices per distance, and the circumradius is not an odd-polygon chord. The punctured odd polygon admits just its missing vertex, by the reflected-pair range and sum argument in the companion proof.

In the full even case a noncentral p with only old pinned distances would use all s old values twice. A vertex axis has two singleton levels and therefore cannot do this. A midpoint axis instead has s paired levels at half-step angles. All ranks would be used in order, so the first three yield the gap-phase contradiction. Thus the only possible clean extension of a full even polygon is its center, and only when 6 divides its order, so that the unit circumradius is an old chord. This proves the claimed single-clean-site bound in all three cases, independently of any second-distance incidence estimate.

If a larger finite extension has the single new value D, each additional point must be clean by the exceptional-spoke exclusions; at most one such point exists, and it has no D edges to C. Thus D never occurs. This completes the proof.

## Consequence for arbitrary planar diameter graphs

For any finite A let q count its positive distances and let C⊂A be strictly convex and avoid the global diameter. If m=|C|≥8 and m≥2(q−1), Altman's theorem gives floor(m/2)≤q(C)≤q−1≤floor(m/2). Equality implies the impossible extension above. Consequently **every D-free convex C of size m≥8 has m≤2q−3**. Equivalently q≥floor(m/2)+2 if m is even, and q≥floor(m/2)+2 if m is odd as well (round up (m+3)/2). In particular, for any diameter-free configuration whose planar convex hull has at least eight vertices, those vertices themselves may be used for C in any larger configuration of larger diameter. This is an ordinary geometric lower bound using Fishburn and Altman. It is not a canonical Lean solution of Erdős 132.

The mate-exposure construction in the companion note now allows *any* independent retained set of diameter endpoints; no additional hypothesis on the missing endpoints is required. The original construction for exactly two disjoint diameter edges can likewise retain endpoints with an arbitrary pattern of cross-edges of the top distance, provided the retained set is independent and its witnesses cover sufficiently many other vertices.

The quantitative fresh-distance argument for full regular polygons predates this note on W50. See [regular polygon extensions](../../regular-polygon-extensions.md), [odd regular one-new-distance extensions](../../notes/odd-regular-polygon-one-new-distance.md) and [the earlier signed-spoke estimate](../../notes/circle-with-outliers.md). The paper above treats all minimal convex hosts, including the even and one-vertex-deleted families, and derives the color-free convex-subset implication.
