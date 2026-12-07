# An explicit minimum-degree interval for all graphs mapping to Vega16

Let H be a finite simple graph admitting a homomorphism to the original 16-vertex Vega graph. Give its occupied vertices positive real weights summing to one. The weighted minimum degree δ is the smallest total neighbor weight of an occupied vertex. Write β for the minimum unordered edge mass of a fractional half.

* If δ ≥ 1/3 − 1/150,000, then β ≤ 1/50.
* If δ ≥ 1/3 − 1/2,000,000, then equality holds exactly for a complete blow-up of a five-cycle in which all five classes have weight 1/5.
* For an ordinary n-vertex graph in the first interval there is a set of exactly ⌊n/2⌋ vertices spanning at most n²/50 edges. In the second interval the ordinary edge bound is attained only by a balanced complete five-cycle blow-up with even class sizes, and every such graph attains it.

The statements allow any image of the homomorphism. They impose a degree condition only on vertices actually present. A previous all-index theorem gave a subthreshold interval and the equality classification. Its explicit index-three sufficient degree loss is 1/(12,000,000·144⁹). The improvement here is the numerical interval for this particular host, including every nonsurjective map. The computation also gives direct strict bounds and a classification of the occupied supports on the one-third boundary. [Earlier uniform theorem](https://github.com/tharunekam/math-work/blob/45510bb21977e73aa4b4d23fec9efdfa7941b35f/research/math-fleet/workers/w113/notes/higher-vega/minimum-degree/Uniform-subthreshold-ordered-hosts.md) · [Earlier explicit index-dependent bound](https://github.com/tharunekam/math-work/blob/45510bb21977e73aa4b4d23fec9efdfa7941b35f/research/math-fleet/workers/w113/notes/higher-vega/minimum-degree/Interval-host-degree-denominators.md)

## The finite calculation

| Quantity | Exact count |
|---|---:|
| Original sixteen-site support masks | 65,536 |
| Supports with an unrestricted rigid Vega13 or Andrásfai map | 65,420 |
| Further supports with an unrestricted Bispo bound | 8 |
| Supports outside the rigid map domains | 116 |
| Orbits of these 116 under the four specified physical automorphisms | 44 |
| Empty degree polytopes at 1/3 among the 44 representatives | 6 |
| Representatives admitting strictly positive capacity throughout their support at degree at least 1/3 | 12 |
| Representatives admitting strictly positive capacity throughout their support at degree strictly above 1/3 | 4 |
| Total primitive vertices of the closed one-third polytopes | 240 |
| Total primitive vertices in the parameter polytopes | 25,092 |
| Exact mixed entries used in the closed physical lotteries | 1,364 |

For a fixed occupied mask S let Pₛ(t) consist of all nonnegative probability vectors w on S such that every row of the induced neighborhood matrix has weight at least t. Taking the closure allows coordinates to vanish while retaining all rows indexed by S. When a homomorphism has occupied image S, its pushed-forward weights belong to this polytope. Each source vertex can have neighbors only over neighboring target sites. The replay validates the physical adjacency, the positive maps into Vega13, A4 and the fourteen-site Bispo host, and both generating automorphisms before counting the 65,536 supports. [Original physical mappings](../vega16-support-certificates.json) · [Bispo mappings](../bispo-domains/bispo-domains.json)

A nonempty closed degree polytope admits a point positive on all S exactly when every coordinate is positive at some vertex. Averaging one witness per coordinate proves sufficiency. Averaging additionally one strictly improving vertex for each neighborhood row similarly decides whether strict minimum degree is possible. The census records these decisions separately for each representative.

## Strict bounds at the closed threshold

For the 108 supports outside both unrestricted covers, the [closed certificate](degree-third.json) gives strict numerical prices on every nonempty Pₛ(1/3). At a primitive capacity v of mass M, a permutation fills twice the capacity in its indicated order until the selected vector y has total M. Then y/(2M) is a feasible physical half. To bound a mixture of the normalized capacities, mix their normalized halves using the same coefficients for each fixed order. With positive ticket weights pᵣ summing to one, the expected unordered cost relative to 1/50 has mixed entries

$$r_{ij}=\frac{25\sum_r p_r y_{ir}^{\mathsf T}A y_{jr}}{4 M_i M_j}.$$

Several certificates include nonnegative multiples of squares. For rational sₖ ≥ 0 and integer values dₖᵢ the checker verifies rᵢⱼ + ∑ₖ sₖdₖᵢdₖⱼ ≤ B < 1 for every pair. For convex coefficients λᵢ each added term gives sₖ(∑ᵢ λᵢdₖᵢ)² ≥ 0. Thus some actual physical half has unordered cost at most B/50. The replay checks every box constraint, mass, ticket and corrected entry with exact arithmetic.

In eight representative cases the computation cuts at independent-set weight 41/100. Below that level it enumerates the complete intersection with the maximal independent-set inequalities. Six such intersections are empty. Each of the other two has five vertices. Above that level Razborov's independent-set estimate gives β ≤ α(1/2−α)/2 ≤ 369/20,000 when α < 1/2. At α ≥ 1/2 there is an independent half. The relative upper bound in this case is 369/400. [Independent-set inequality and probability normalization](https://github.com/tharunekam/math-work/commit/49ef5bba309c8787d8b4f46188bda5060ab80502)

The eight Bispo-only supports give five representative cases. To retain the equality result in the second interval, we use the quantitative conclusion of the earlier uniform ordered-host theorem. For each b < 1/100,000 sufficiently close to 1/100,000, a positive weighting sufficiently close to degree 1/3 with β ≥ 1/50−b forces a homomorphism of its graph to the five-cycle. The exact replay excludes this map on each of the five graphs. Given any w in the closed Pₛ(1/3), adding an arbitrarily small positive uniform component makes all its coordinates positive while its minimum degree tends to at least 1/3. Continuity of β and then b increasing to 1/100,000 give β(w) ≤ 1/50−1/100,000. The sufficient degree loss in that earlier theorem need only be positive for each fixed b. The varying-degree calculation below supplies the explicit constants here. [Original inverse theorem](https://github.com/tharunekam/math-work/blob/45510bb21977e73aa4b4d23fec9efdfa7941b35f/research/math-fleet/workers/w113/notes/higher-vega/minimum-degree/Uniform-subthreshold-ordered-hosts.md)

## Exact control as the degree decreases

For each representative S consider the bounded polytope of pairs (w,t) with 333/1000 ≤ t ≤ 1/3, w ≥ 0, ∑w = 1 and Aₛw ≥ t1. Start with the product of the probability simplex and that closed interval and intersect with each neighborhood inequality. Every new vertex is an old surviving vertex or the intersection of a crossing edge with the cutting plane. The discovery enumeration identifies edges by the exact rank of their common active rows. The independent replay identifies an edge by checking that the minimal common face contains exactly its two endpoint vertices. Both enumerations give identical sorted primitive vertices throughout all 44 cases.

For each parameter vertex (w,t) below the top plane, the [variation certificate](degree-variation.json) bounds the total variation distance to a vertex of Pₛ(1/3) by Lₛ(1/3−t). It compares every top-plane vertex using integers. A top-plane vertex uses itself. For an arbitrary point of the parameter polytope, mix these witnesses with the same convex coefficients. Convexity of total variation gives a point v of Pₛ(1/3) with TV(w,v) ≤ Lₛ(1/3−t). In the six cases with an empty top slice the whole parameter polytope is empty.

For two probability weightings on the same graph, |β(w)−β(v)| ≤ TV(w,v)/2. Starting from a minimizing half of v, discard the part exceeding w in each coordinate. Redistribute exactly the discarded mass into unused capacity to obtain a half of w. The mass moved is at most TV(w,v). Along the segment joining the two halves every edge-cost gradient coordinate is a neighborhood mass between zero and 1/2. The change of cost is therefore at most half the moved mass. Interchanging w and v proves both directions.

The replay adds Lₛ times the appropriate degree loss divided by two to every closed numerical bound. For the 108 supports outside the unrestricted Bispo and rigid covers, the result is strictly below 1/50 even at loss 1/150,000. The other eight already have the unrestricted weak bound. At loss 1/2,000,000 all 116 are strictly below 1/50, with uniform slack of at least 1/4,000,000. The established rigid host theorems characterize equality on the 65,420 remaining masks.

Finally pull a half back proportionally within each color class. Source edges only occur over target edges and the unordered edge mass can only decrease. For a uniform source, reduce the selected mass in vertex units to ⌊n/2⌋ if necessary, then move mass between pairs of fractional vertex coordinates. The edge count along each such interval is linear or concave quadratic, so an endpoint costs no more. The integer total gives an actual vertex set. Strict fractional slack implies strict ordinary slack. The earlier rigid host theorem applies to the source graph itself on the rigid domains. In an ordinary balanced complete five-cycle blow-up a multiple of ten vertices is necessary for n²/50 to be integral, and taking two nonadjacent full classes and half of a third attains the sharp lower bound.

Run `python3 replay.py` in this directory with NumPy. The physical costs, square terms, total variation distances and final comparisons use integers and rational numbers. The two JSON files supply the numerical proof independently of the search programs.
