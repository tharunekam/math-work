# A strict sparse-half theorem on the full sixteen-site Vega graph

Let G be the original 16-site, 41-edge Vega graph with its physical numbering 0 through 15. Give its vertices arbitrary nonnegative real weights w of total one. Write α(w) for the largest weight of an independent set and E(h) for the sum of hᵢhⱼ over unordered edges. If α(w) ≤ 9/26, then there is a feasible half, meaning 0 ≤ h ≤ w and ∑h = 1/2, with

$$
 E(h) \le \frac{1}{50}\frac{6{,}083{,}517{,}425}{6{,}084{,}006{,}084}<\frac1{50}.
$$

This theorem applies for every choice of occupied sites among the original 16, including all 16 sites together. The cap contains the regular positive weighting, whose independence ratio is 21/62. The following two whole-domain certificates give different guarantees.

| Independence ratio at most | Extreme capacities | Physical selection orders | Unordered mixed entries | Maximum mixed cost relative to 1/50 |
|---|---:|---:|---:|---:|
| 21/61 | 1,861 | 14 | 1,732,591 | 89,129,259,575 / 89,304,089,304 |
| 9/26 | 2,269 | 23 | 2,575,315 | 6,083,517,425 / 6,084,006,084 |

## Constructing the complete capacity polytope

Let A be the symmetric adjacency matrix. The regular weighting c is (1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1)/62. Direct integer arithmetic gives Ac = a₀1 where a₀ = 21/62. The 16 neighborhoods are distinct maximal independent sets. Together with enumeration of all 30 maximal independent sets this gives α(c) = a₀. For every other probability weighting, α(w) ≥ cᵀAw = a₀. Equality forces every neighborhood weight to equal a₀ because every cᵢ is positive. The invertibility of A then gives w = c.

For a cap t > a₀ put u = t1 − Aw. Before imposing the site nonnegativity inequalities and the other 14 maximal independent sets, the neighborhood inequalities give exactly the simplex u ≥ 0, cᵀu = t−a₀. The equation follows from the total mass of w. Conversely the inverse affine map has total mass one because A is symmetric and invertible and Ac = a₀1. Its 16 vertices, in the original coordinates, are

$$
 v^{(i)} = (t/a₀)c - ((t-a₀)/c_i) A^{-1}e_i .
$$

Some initial coordinates can be negative. Intersect this simplex with all 16 site nonnegativity conditions and all 14 other maximal-independent-set inequalities. The resulting polytope consists exactly of the real capacities in the theorem. The replay constructs A and its rational inverse, enumerates the maximal independent sets, and performs all cuts. Each retained old vertex and each intersection with a crossing edge is included. Two distinct vertices form an edge precisely when the intersection of their common active facets contains just those two vertices. Redundant defining inequalities preserve this criterion. Primitive integer representatives are obtained by clearing denominators. A second enumeration during discovery used integer ranks of common active hyperplanes and produced byte-identical ordered lists of primitive vertices for both caps.

## Bounding physical edge mass

Write vᵢ for a primitive cap generator and Sᵢ for its mass. For an order r, form a vector yᵢᵣ by visiting actual vertices in the indicated order and filling up to 2vᵢ until the total is Sᵢ. Thus yᵢᵣ/(2Sᵢ) is a physical half of vᵢ/Sᵢ. Let tᵣ be the positive integer ticket count assigned to order r and T their sum. The program checks each unordered pair of generators, including the diagonal. Its exact ratio is

$$
 \frac{25\sum_r t_r y_{ir}^{\mathsf T} A y_{jr}}{4T S_i S_j}.
$$

For arbitrary w, choose convex coefficients expressing it as a mixture of normalized cap generators. For each order, use those same coefficients on its normalized generator halves. This gives a feasible half. Averaging its unordered cost with the ticket probabilities interpolates the checked mixed costs, so one physical outcome attains the bound. The certificate for each domain uses 1,000,001 tickets.

## A single explicit half near the least possible independence ratio

If α(w) ≤ 847/2500, one fixed choice works for every such w. In physical vertex order it is (0,0,0,327,355,81,0,0,819,0,696,819,0,653,0,0)/7500. Its unordered edge mass is exactly 122,759/6,250,000. To prove feasibility on the entire cap, the [seven coordinate certificates](fixed-half.json) give an offset b and nonnegative rational coefficients λᵢ on actual independent sets I for each used site j. They verify pointwise that b − ∑λᵢ1ᵢ ≤ eⱼ, which implies wⱼ ≥ b − α(w)∑λᵢ ≥ hⱼ. The fixed vector sums to 1/2.

## Graphs admitting a homomorphism to the full template

For a finite simple graph H on n ≥ 1 vertices mapping to G, suppose its independence number is at most 9n/26. Push uniform mass forward to G. Independent sets pull back to independent sets, so the pushed mass satisfies the same cap. Pull the chosen half back in proportion to the vertex mass of each colour class. Only allowed class pairs can contain edges of H, so the physical bound carries over. Scale the selections on H into [0,1]. Decrease their sum to ⌊n/2⌋ if necessary. Vary two fractional coordinates oppositely until one becomes integral. The edge count along this line is linear or concave quadratic, so some endpoint has cost at most the starting value. Iterating gives exactly ⌊n/2⌋ vertices with at most n² times the displayed unordered bound in induced edges. The same transfer uses the stronger numerical bound in the first row for α(H) ≤ 21n/61.

Run `python3 replay.py certificate-9-26.json` and `python3 replay.py certificate-21-61.json` with NumPy and a C++20 compiler. Run `python3 verify-fixed-half.py` to check the fixed selection. The [9/26 certificate](certificate-9-26.json) and the [21/61 certificate](certificate-21-61.json) include the literal orders, positive ticket counts, exact maxima and hashes of the regenerated extreme capacities.
