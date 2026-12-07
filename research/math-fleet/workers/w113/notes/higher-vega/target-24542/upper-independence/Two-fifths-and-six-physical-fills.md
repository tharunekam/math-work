# The critical independence boundary and a uniform upper strip on mask 24542

Give the twelve original Vega sites 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12 and 14 nonnegative weights summing to one. Let α denote the greatest mass of an independent set and β the least unordered edge mass of a physical half. Put η = 2^(−2^2062). Then
\[
  \alpha\ge\frac25-3\eta^2\quad\Longrightarrow\quad\beta\le\frac1{50}.
\]
Equality holds precisely when the occupied physical graph is a complete blow-up of a pentagon with mass 1/5 in each class. The conclusion holds at the critical value α=2/5 on the whole twelve-site simplex. In particular, every weighting positive on all twelve sites is strictly sparse at α=2/5.

The uniform strip is very narrow. Six physical fillings give much larger regions for specific weights in the three remaining original cases. Suppose α≤2/5 and write t=2/5−α and r=1/2−α. In one of the listed regions take the larger of the two products in its row. If that product exceeds 3t/10+t², a physical half has cost strictly below 1/50. The corresponding weak comparison suffices for the weak upper bound.

| Original case | Maximum independent set | First product | Second product |
|---|---|---|---|
| 7 | {3,4,8,10} | min(r,w₂) w₄ | min(r,w₁₁) w₃ |
| 85 and 87 | {6,7,9,11,14} | min(r,w₁) w₇ | min(r,w₄) w₆ |

## Six fixed physical fillings

Take the entire maximum independent set I and fill the remaining mass r from a disjoint independent set J. Give priority to a site j in J. For the listed donor k in I, on the entire specified price region the mass of J is at least r. Every site of J has I-neighbour mass at most 1/5+t. The priority site has I-neighbour mass at most 1/5+t−wₖ.

| Case | Filling set J | Priority j | Donor k |
|---|---|---:|---:|
| 7 | {1,2,12} | 2 | 4 |
| 7 | {6,11,14} | 11 | 3 |
| 85 and 87 | {1,2,12} | 1 | 7 |
| 85 and 87 | {3,4,8} | 4 | 6 |

All edges of the resulting half join I to J. The fill takes exactly min(r,wⱼ) from the priority site. Its cost is therefore at most
\[
 (1/5+t)r-\min(r,w_j)w_k
 = 1/50+3t/10+t^2-\min(r,w_j)w_k.
\]
Each capacity or price guard is homogeneous linear before normalizing the full mass. The replay verifies all of them on every original primitive ray, so the same inequalities hold on every nonnegative combination. The separate price comparisons number 34,854 across 5,809 primitive generator incidences. On the top plane α=2/5 the three complete faces have 216, 100 and 278 generators respectively.

## A uniform consequence

The [proper-coordinate theorem](https://github.com/tharunekam/math-work/commit/b897e8ccf6d84e6bd0a12f475b08273755fbacf3) covers any weighting on these twelve sites with a coordinate at most η and gives the exact equality graph there. Otherwise all four coordinates in either row of the product table exceed η. In the range 0≤t≤3η² one has r≥1/10>η. Each product then exceeds η², whereas 3t/10+t²≤(9/10+9η²)η²<η². Thus the two physical fillings give strict slack. In the other 91 original cases the [whole-region equality theorem](../zero-fibre/Equality-on-91-original-price-cones.md) already covers arbitrary weights. The original price forest accounts for the elementary fill cases preceding these 94 signed regions. When t>0, an elementary extension in the price forest uses an independent set of residual mass r on which each price is at most 2α−3/5=1/5−2t. Its cost is at most (1/10+t)(1/5−2t)=1/50−2t². At an equality between linear guards one obtains the same weak inequality by closure. For a weighting lying only on boundaries of elementary and signed regions, take a convergent subsequence of full-dimensional regions. There are finitely many elementary independent-fill types; their displayed strict bound remains strict at each fixed t>0. On the closure of a signed region use its own certificate.

## Equality at the critical value, including the elementary price cells

It remains to check an elementary boundary at t=0, where the tangent bound alone loses strictness. Suppose the weight is positive on the twelve sites and let I be any maximum independent set. A price is the mass of the neighbours of an outside vertex in I. If an independent set consisting entirely of vertices of price strictly below 1/5 has mass at least 1/10, adding mass 1/10 from it to I gives strictly less than 1/50. Otherwise all such sets have mass strictly less than 1/10.

If a vertex has price 1/5 and its neighbourhood inside I is a singleton or the complement of a singleton in I, one physical vertex has mass 1/5. The [heavy twin class theorem](../../Heavy-twin-stability.md) gives the bound and exact equality classification. A singleton satisfies the twin-class hypothesis.

For the remaining case the [nineteen positive integral centres](inward-centers.json) supply a probability weighting b for each possible owner I. At b the set I uniquely maximizes independent mass and b(I)<2/5. For every physical outside-neighbour pattern P⊆I with both P and its complement in I of size at least two, b(P)>2b(I)−3/5. Mix the boundary weight with an arbitrarily small positive fraction of b. The new weighting has α<2/5 and I is its unique owner. Each previously tied price now strictly exceeds the new eligibility threshold 2α−3/5. Prices originally above or below 1/5 retain their strict side by continuity. Empty and full patterns cannot have price 1/5 at the original weighting. Thus the only eligible independent sets are exactly those former strictly cheap sets. Each of them remains strictly short of the required mass, by finiteness.

Every sign and failure inequality in this perturbed physical price chart is now strict. The [exact original price forest](../../capacity-price-cones/24542-price-forest.json) therefore places it in one of the 94 signed cases up to physical automorphism. The original weighting belongs to its closure. The 91 complete rigidity results and the three product estimates above give the full equality classification on these closures. This disposes of every full-positive critical weighting. A zero coordinate was already covered by the proper-coordinate theorem.

For α>2/5 and α<1/2 use Razborov’s large-independent-set estimate β≤α(1/2−α)/2<1/50. For α≥1/2 an independent half exists. At α=2/5, every balanced complete pentagon attains 1/50 by the five equal classes calculation. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

Run `python3 verify-fills.py` with Node and NumPy. It reconstructs all three original ray sets from the signed inequalities by exact common-face incidence and tests all displayed fills and all nineteen centres by integer arithmetic.
