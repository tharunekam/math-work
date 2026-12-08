# Diameter matchings, bank quotas and the cyclic order of the endpoints

Suppose a normalized planar configuration at the conjugation-stable F25 place has t distinct doubled digits, each carrying a diameter segment, and one site in each of its other s−t digits. Here n=s+t. For every t≥13 and every possible s≤25 this configuration has at least two rare distances. The following exact tests prove this for 13≤t≤18. MATCHED-ENDPOINT-DEGREES.md proves it for 19≤t≤25. The local geometry below applies to every matching size.

## Counting edges before a chart lift

Let T be the t marked digits, W the s−t singleton digits and h a nonzero F5 norm. Write d_h(a) for the degree of digit a within the graph on T joining norm-h pairs. Let A_h be the number of marked digits of positive degree. The marked–marked edges in bank h number P_h=2Σ_(a∈T)d_h(a), since every marked residue pair supplies four physical edges. Let E_h denote the total physical edges of this norm, counting edges from T to W twice and edges within W once. The true diameter cannot occur in these cross banks, since its squared length has positive valuation.

Assume each actual non-diameter hue occurs on at least n+1 edges. Its bank can contain at most floor(E_h/(n+1)) different hues. Furthermore, for any fixed non-diameter hue, the graph it induces on the diameter endpoints has maximum degree two by MATCHED-ENDPOINT-DEGREES.md. In bank h that graph has at most 2A_h nonisolated vertices and at most 2A_h edges. Each true hue therefore consumes at least n+1−2A_h of the E_h−P_h edges with some nonmarked endpoint. A second upper bound is floor((E_h−P_h)/(n+1−2A_h)). Let Q_h be the smaller of these bounds.

The same endpoint-degree theorem gives the necessary inequality Q_h≥max_(a∈T) d_h(a). A bank containing a marked–marked edge has at least two hues by the distinct-midpoint argument. On s≥20 occupied digits the marked–marked bank has at least three hues by MATCHED-NORM-THREE.md, and every bank has at least two by SINGLE-NORM-TWENTY.md. The total lower bounds from the small-mate results and MATCHED-ENDPOINT-DEGREES.md apply simultaneously.

## Saturated incidences at a marked digit

Say h is saturated at a when d_h(a)=Q_h>0. Each endpoint in digit a has 2Q_h marked neighbors in that bank. There are at most Q_h true hues and the degree for each is at most two. Thus each endpoint sees exactly the same Q_h true hues, each twice.

Let z_a be the physical midpoint and u_a the half-difference of the two sites in digit a. The two sums of squared distances to the marked endpoints in its h-neighborhood agree. Subtracting their expansions yields

u_a · Σ_(b∈T:Q(b−a)=h) (z_b−z_a) = 0.

Divide u_a by one real element of the common positive valuation of the short segments, as in MATCHED-DIGIT-LINE.md, and reduce. Writing v_a for its nonzero leading vector gives

〈v_a, Σ_(b∈T:Q(b−a)=h)(b−a)〉=0.

The physical half-differences have equal norm, so the v_a have one common norm. Up to real rescaling this norm is 1 or 2, each with three possible vectors modulo sign. The checker requires compatible directions at all saturated sites and banks.

## Strict monotonicity on both hull arcs

Every diameter endpoint is an extreme point. Indeed, for a strict convex combination of distinct sites the squared distance to any other site is less than the largest squared distance of the sites in that combination. No three selected endpoints are collinear. Two disjoint diameter edges must cross properly. Otherwise they would be two opposite boundary sides in a strictly convex quadrilateral. Adding the strict triangle inequalities through the intersection of that quadrilateral's diagonals would make the sum of those two sides, namely 2D, strictly less than the sum of the diagonals, which is at most 2D.

Order the 2t selected endpoints along the boundary of their convex hull. Each diameter separates exactly one endpoint of each of the other t−1 marked segments onto each side, so its mate is t positions away. The cyclic sequence of residue digits repeats with period t.

For a fixed diameter pair A,A′, put A at the origin with A′ on the positive horizontal axis. All other sites have strictly positive horizontal coordinate. Consider two selected endpoints B,C above that axis with polar angles θ_B>θ_C>0. Their other endpoints lie below the axis. If |B|≥|C|, take W∈AB with |W|=|C|. Let C′ be the diameter mate of C. Its angle θ′ lies between −π/2 and 0. Thus 0<θ_C−θ′<θ_B−θ′<π, implying W·C′<C·C′. This would force |W−C′|>|C−C′|=D. The closed disk about C′ of radius D contains both A and B and therefore W, a contradiction. It follows that |B|<|C|. On the hull arc from A towards A′ the polar angles decrease strictly, by convexity. Distances to A increase strictly on this arc. Reflection gives the same conclusion on the other arc.

For a fixed marked digit a, walk from one of its ends toward its mate along either hull arc. The non-diameter lengths met before the mate form strictly increasing sequences. Their lists of norm banks are reverses of each other because the digit order has period t. For the banks saturated at a, each sequence contains every physical hue of those banks once. After retaining just these banks the two lists must therefore be identical, both recording the increasing physical order of these hues. The restricted list is a palindrome, so at most one saturated bank at a can have odd d_h(a).

## Bounding all cyclic orders

If a hull interval I with distinct endpoints is contained properly in another interval J of index span at most t−1, the chord of I is strictly shorter than the chord of J. Extend one end at a time and apply the preceding monotonicity. For a bank h and digit-order interval [i,j], let L_h(i,j) be the maximum number of norm-h chords in a strictly nested chain of subintervals. The zero-length interval has value zero. Stripping either end gives the exact recurrence

L_h(i,j)=max(L_h(i+1,j),L_h(i,j−1)) + 1_{Q(a_i−a_j)=h}.

At either endpoint of [i,j], every h-neighbor outside this interval supplies a further h-colored extension. On a periodic list of t digits those neighbors can all be taken in strict order, extending beyond the opposite end before reaching the endpoint's mate. Consequently

L_h(i,j) + max(d_h(a_i,outside),d_h(a_j,outside)) ≤ Q_h.

This is a necessary test for every cyclic interval of at most t−1 steps. The depth-first search fixes one digit by cyclic rotation and identifies reverse orders, then appends the remaining digits in every possible order. A prefix is rejected as soon as any of its intervals violates the inequality; a completed order also checks the wrapped intervals.

For t=13, the initial capacities and first-moment tests left 4, 202, 296, 261, 48 and 4 marked/support placements at s=20 through 25 respectively. The palindrome test leaves zero at s=20,21 and 160, 261, 48, 4 at s=22 through 25. Across these four sizes there are only seven distinct (marked-digit mask, quota) profiles. Each of their order searches fails before a ten-digit prefix can be reached. The computations at 14≤t≤18 already have no surviving marked/support placements before the order search.

The driver normalizes T by one of the 1,200 field similarities and checks every subset W of its complement. The orbit transformations permute the individual banks and preserve all geometric tests. Run `node matched-joint-orders.mjs 13 18`; matched-cyclic-orders.mjs exports the interval-order verifier. The companion census records per-size counts and the independent checks at other matching sizes. These arguments prove the stated diameter-matching family. Unrestricted multiplicities need a separate reduction to this family, and a full Lean formalization remains open.
