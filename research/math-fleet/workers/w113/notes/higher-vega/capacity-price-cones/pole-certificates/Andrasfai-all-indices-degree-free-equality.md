# Degree-free equality and a quantitative gap for every Andrásfai index

Let F_d have 3d−1 cyclically ordered sites, with edge differences d through 2d−1. For every finite graph whose positive-weight support maps to some F_d, the minimum unordered edge energy of a physical half is at most 1/50. Equality holds precisely for complete five-cycle blowups whose five class masses are 1/5.

For a fully occupied F_d with d≥3, write δ=minᵢ wᵢ and L=(d−2)δ. Its normalized weighted minimum obeys

    β(w) ≤ (1−3L/10)²/50 < 1/50.

The same bound holds on any source graph when the capacities in this formula are the pushforward to a fully occupied F_d. There is no lower bound on the weighted degrees. Bedenknecht, Mota, Reiher and Schacht previously proved the general 1/50 upper bound for the entire homomorphism class. The new conclusions here are the equality characterization and the explicit positive margin in terms of the smallest image-fibre mass. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## A mean-density and independence calculation

Let α be the maximum independent-set mass, rigidly using all edges of F_d, and let ρ=2Σ_{uv∈E}wᵤwᵥ denote its ordered edge density. Two bounds enter. First, β≤ρ²/8 for every probability vector on an Andrásfai host. Second, for 2/5≤α≤1/2 one has β≤α(1/2−α)/2 by Razborov's Theorem 3.6. The latter applies to rational capacities by even-denominator blowups, and to all real capacities by approximation and compactness. At the endpoints of the indicated range the theorem's actual hypothesis α≥3/8 leaves room for rational approximation; when α≥1/2 an independent half is available. [Razborov, *More about sparse halves in triangle-free graphs*, Theorem 3.6](https://arxiv.org/abs/2104.09406)

For the first bound, replace the cyclic sites by successive intervals of their masses. Let R(x) be the start of the first forward neighbor site of the site containing x, on the periodic real-line lift. Then R is nondecreasing, and a(x)=R(x)−x is periodic with mean b=(1−ρ)/2. The identity counts a single orientation of each ordered mass pair at identical or distinct nonadjacent sites. Equivalently integrate on site j to get wⱼ(Σ_{r=0}^{d−1}wⱼ₊ᵣ−wⱼ/2). Choose u minimizing a periodic primitive of a−b. Thus ∫ᵤᵘ⁺ʰ a(x) dx≥bh for every h≥0. In the interval of mass q beginning at u, only a prefix of length h can have later neighbors in the interval. Its unordered energy is bounded above by ∫ᵤᵘ⁺ʰ (u+q−R(x))dx ≤(q−b)h−h²/2. With q=1/2 this is at most ρ²/8. This proof and the simultaneous interval version are in `notes/higher-vega/minimum-degree/Five-cycle-stability.md` at 8a149f4766c286590eb7e1a67a7246832feb976f.

Write N=3d−1 and let Dᵢ be the actual weighted degree of site i. Every neighborhood is independent, so Dᵢ≤α. The graph is d-regular as an unweighted graph, hence ΣDᵢ=d, while ρ=ΣwᵢDᵢ. Consequently

    ρ ≤ α−δ(Nα−d).

For d≥3, split at α₀=2/5+2L/25. If α≤α₀, the upper affine function of α has slope 1−Nδ≥0. Since N(2/5)−d=(d−2)/5,

    ρ ≤ α₀−δ(Nα₀−d) ≤ 2/5−3L/25.

The density bound gives the claimed result. If α≥α₀ and α≤1/2, Razborov's bound decreases on this interval. At α₀ the exact difference is

    (1−3L/10)²/50 − α₀(1/2−α₀)/2 = L²/200.

The independent-half case completes the estimate. Here 0<L≤(d−2)/(3d−1)<1/3.

## Passing to the least occupied index

There is an explicit homomorphism F_d−{0}→F_{d−1} for d≥2. Contract the three forward unit gaps beginning at 0,d−1,2d−1, and map each surviving site to the number of remaining unit gaps from zero to that site, modulo 3d−4. The three gap starts have circular spacings d−1,d,d. The only window of d consecutive gaps containing two starts is the window beginning at the deleted site zero. Therefore every edge with surviving endpoints advances at least d−1 image gaps in each circular direction. It is an edge of F_{d−1}. Rotation gives the same assertion for any omitted site.

For a nonempty weighted source choose the least Andrásfai index admitting a homomorphism of its positive support. Its image is full by this explicit map. Index one is bipartite and permits an independent half. At index d≥3 the displayed positive gap excludes equality. At index two the target is a pentagon. For equality its independence mass must equal 2/5: below this, ρ≤α and the density bound is strict; above this, the independence bound is strict. In addition ρ=2/5 is necessary. All five weights are positive and all five weighted degrees are at most α, so all five degrees equal 2/5. The equations for the two neighbors of each site give equal weights 1/5 on the odd cycle.

Pushforward of capacities and proportional pullback of a target half preserve admissibility and can only decrease the source unordered energy. On a balanced pentagon target, a missing positive edge between two neighboring fibres forces a strict saving. Take all of one of those fibres, half of the next, and all of the unique third fibre nonadjacent to both. The target energy is 1/50, and the proportional source lift omits half the product of the capacities of the missing endpoints. Conversely, a complete balanced pentagon blowup has exactly the balanced five-cycle minimum 1/50.

## Original Vega16 corollary

The 152 newly covered F₄ supports in Vega16-combined-Andrasfai-and-sharp-transfer.md all map onto F₄ at every valid F₄ map. Indeed, a missing site would give a map into F₃ by the explicit contraction. The map (0,1,10,3,4,11,6,9) in original Vega16 site numbering maps all eight F₃ sites into the embedded Vega13, contradicting the certified Vega13 obstruction for each of these 152 supports. Each completely occupied one of these supports is strictly sparse, with β≤(1−3δ/5)²/50 for its smallest F₄ fibre. The actual minimum original positive vertex mass can replace δ to give a weaker bound independent of the chosen map.

Together with `release/all-weightings/Vega13-equality.md` (Git blob 64e92b6e300ca963f58f6c3ecfdf475ed98369f5), this proves the complete balanced-C₅ equality characterization for every weighting on all 65,420 supports covered by the two target families. If some specified capacities vanish, classify the smaller actual positive support.

The argument for every index is the symbolic proof above. `node verify-andrasfai-degree-free-gap.mjs` also checks the scalar polynomial identities exactly, checks the source F₃ map and exhaustively tests the gap contraction on every edge for each d=2,…,128.
