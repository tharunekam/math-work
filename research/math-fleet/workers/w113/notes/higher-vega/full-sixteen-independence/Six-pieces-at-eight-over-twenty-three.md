# A strict sparse-half bound at independence ratio 8/23 on the full Vega16

Let G be the physical 16-vertex, 41-edge Vega graph, and give its vertices arbitrary nonnegative real weights w of total one. Let α be the greatest weight of an independent set and let β be the minimum of the unordered edge mass over all subvectors of w of mass one half. Then
\[
 \alpha\le8/23\quad\Longrightarrow\quad
 \beta\le\frac{1}{50}\,\frac{2115639125}{2116002116}.
\]
The upper bound is approximately 0.01999656909. It holds on the complete closed cap, including its boundary and every choice of occupied sites. The least possible independence ratio on this graph is 21/62. The earlier [single-region bounds](A-full-Vega16-independence-theorem.md) reach 9/26.

## Geometry and exact mixed costs

The [vertex construction](geometry.py) inverts the original adjacency matrix and clips the 16-neighbourhood simplex by site nonnegativity and the remaining 14 maximal independent sets. At 8/23 the result has 2,631 extreme points. Five signed cuts partition it into six closed polytopes. At each branch both signs of the same homogeneous linear form are admitted. Thus each cut covers its entire parent, including intersections with the separating hyperplane. The coefficients appear in the [certificate](certificate-8-23.json), where P is the nonnegative side and N the nonpositive side.

| Piece | Extreme points | Physical orders | Unordered pairs including diagonal | Maximum relative cost |
|---|---:|---:|---:|---:|
| PP | 6,615 | 21 | 21,882,420 | 3,171,939,475 / 3,173,996,826 |
| NP | 2,441 | 3 | 2,980,461 | 12,597,049,225 / 12,696,012,696 |
| NN | 4,674 | 26 | 10,925,475 | 2,115,639,125 / 2,116,002,116 |
| PNP | 4,204 | 9 | 8,838,910 | 303,659,941 / 304,704,000 |
| PNNP | 8,775 | 20 | 38,504,700 | 253,597,937 / 253,920,000 |
| PNNN | 9,907 | 22 | 49,079,278 | 169,079,581 / 169,280,000 |

Each order fills original sites until half the capacity has been taken. At a point of a polytope, express the point as a convex mixture of its normalized vertices. For each physical order, take the same mixture of its vertex selections. This gives a feasible half at the point. With the indicated positive integer ticket counts, the expectation of its unordered edge cost is a convex combination of the checked polarized entries. Some outcome therefore attains the asserted bound. The maximum across all six pieces occurs in NN. The 36,616 vertex incidences count shared boundaries separately. There are 101 order entries and 132,211,244 checked integer pairs.

Two complete geometric constructions agree at every final leaf. The discovery pass intersects the common tight inequality faces and counts their vertices. The independent [subdivision replay](split-facets.cpp) tests rank 14 of shared physical equalities over a prime field. Rank 14 is sufficient since both endpoint rays lie in the kernel. When modular rank falls short, it counts all vertices of the common face before deciding. The resulting extreme points agree byte for byte with the hashed ordered primitive lists. A third implementation independently inverted the neighbourhood system, enumerated all 30 maximal independent sets and reconstructed the 2,631 root vertices and all six primitive leaf files. Its separate audit sampled 384 polarized costs exactly, with receipt SHA-256 eeabf671d6270d4cf17457ebd302e13df9088b312b71f4e4c79af9a2776a5c06. The [integer cost checker](verify-orders.cpp) checks feasibility and mass of every physical selection and recomputes every entry with wide integers. Run `python3 replay-split.py` from this directory with NumPy and a C++20 compiler.

## Consequences for finite graphs and nearby weights

For every n-vertex graph H admitting a homomorphism to G with independence number at most 8n/23, some set of exactly ⌊n/2⌋ vertices spans at most n² times the displayed absolute bound. Push uniform mass forward along the homomorphism. The inverse image of every template independent set is independent, so the weight satisfies the required cap. Pull a certified half back proportionally within each fibre, scale its coordinates by n, and discard excess weight to reach ⌊n/2⌋. Vary two fractional coordinates by opposite amounts. The induced edge count is linear or concave quadratic along this segment, so at least one endpoint has no greater cost. Iteration produces the integral set. Missing edges between compatible classes only lower its cost.

More generally, the weak 1/50 bound holds whenever the pushed independence ratio is at most
\[
 1140793517989/3279780774358 = 0.3478261495\ldots.
\]
Indeed, let ρ=2115639125/2116002116, L=(1−ρ)/25 and a₀=21/62. Mix the original capacity with fraction L of the positive regular weighting from the single-region proof. By convexity of independence mass the mixture is in the 8/23 cap if α≤(8/23−La₀)/(1−L), which is the displayed rational. The mixture is within total variation L of the original capacity. Moving a half between two capacity vectors costs at most half their total variation: clip the old half to the new capacities and redistribute the deficit. The edge-cost gradient along the move is between zero and one half at every site. Therefore β at the original point is at most ρ/50+L/2=1/50. The same estimate leaves strict slack when the original independence ratio is strictly below that enlarged threshold, by taking a smaller mixing fraction whenever a mix is needed.

## Radial extension using the actual six regions

The weak bound extends to
\[
 \alpha\le\frac{26569640726249}{76387676387600}
 =0.3478262722828684\ldots .
\]
It is strict below that threshold. Put a=8/23, a₀=21/62 and let c be the positive regular weighting. For α>a write u=c+(a−a₀)(w−c)/(α−a₀). Convexity of independence mass puts u in the closed cap α(u)≤a. Choose any certified piece j containing u. Let Dⱼ be the maximum TV(v,c) over its normalized extreme capacities and let ρⱼ be its exact checked relative cost. Convexity of total variation gives TV(u,c)≤Dⱼ. The radial identity TV(w,u)=(α−a)TV(u,c)/(a−a₀) bounds the energy loss by (α−a)Dⱼ/[2(a−a₀)]. Thus the weak bound holds through the minimum, over the six pieces, of a+(a−a₀)(1−ρⱼ)/(25Dⱼ). That minimum occurs in NN, with D=722/2139, and is the displayed rational. The finite-graph pullback and rounding above apply with the same enlarged independence hypothesis.

The replay recomputes every Dⱼ from the original integer vertex list using all 36,616 vertex incidences. The cut and physical cost verifications are unchanged.
