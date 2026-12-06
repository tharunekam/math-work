# Poisson threshold for a random subset to define the cubic moment curve

Independently retain each parameter of the cubic moment curve G⊂F_q³ with probability p₀, in characteristic greater than three. Let Y_q count the points outside G that can be adjoined to the retained set while preserving the full B₃ property, with repeated summands allowed. For fixed real x, take

    q² p₀⁵/12 = 3 log q + x.

Then Y_q converges in distribution to a Poisson random variable with mean e^{-x}. In particular the probability that the sampled seed has G as its unique maximal B₃ completion tends to exp(−e^{-x}). The sharp sampling threshold is p₀=(36 log q/q²)^{1/5} in the usual multiplicative sense. This complements the deterministic bounds and erasure law in [SparseMomentDefiningSets.md](SparseMomentDefiningSets.md).

## Intersections for different outsiders

For w∉G let H_w be the five-uniform hypergraph whose edges are distinct-site witnesses w+γ(b)+γ(c)=γ(a)+γ(e)+γ(f). The [curve-incidence calculation](MomentCurveUniqueCompletion.md) gives |H_w|=q²/12+O(q^{3/2}), vertex degrees at most q, and pair codegrees at most four. A given support has exactly one orientation for a fixed w, since its total sum and w determine twice the positive triple sum and the curve is B₃.

For distinct w,w′, the two hypergraphs share at most q+4 edges. On a common support let P,P′ denote the three-element positive subsets. Distinct outsiders force P≠P′. If P,P′ differ by a single exchange, then (w′−w)/2 is the difference of the two exchanged curve vertices. The nonzero difference determines their ordered pair uniquely by the B₂ property. At most four edges of H_w contain this pair. Otherwise P,P′ intersect in exactly one vertex z. The other four signs are reversed, so w+w′=2γ(z); in this notation z is the parameter of the unique common positive site. At most q edges of H_w contain it. Both bounds include non-generic pairs of outsiders.

## Factorial moments of missing five-site obstructions

Fix an integer r≥1 and distinct outsiders w₁,…,w_r. Merge duplicate edges in the union of H_{w_i}. The preceding estimate bounds the number removed by O_r(q). The expectation μ of the number of retained edges of the union is therefore

    μ = r(3 log q+x) + O_r(q^{−1/2} log q).

For ordered distinct edges in that union, the sum Δ of joint retention probabilities for intersecting pairs is O_r(q³p₀⁹+q²p₀⁶)=o(1). This follows from the degree and codegree bounds as in the sparse-seed proof; they increase by at most a factor r in the union. The upper Janson bound for avoiding every edge is exp(−μ+Δ/2). The Harris inequality for the decreasing edge-avoidance events bounds the same probability below by (1−p₀⁵)^{|union|}=exp(−μ+o(1)), because |union|p₀^{10}=o(1). Thus the probability of missing all these outsiders is

    q^{-3r} exp(−rx)(1+o(1)),

uniformly in the r distinct outsiders. [Janson inequalities and Harris correlation](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=122)

If Y'_q counts outsiders having no retained five-distinct witness, summing this probability over ordered r-tuples gives E[(Y'_q)_r]→e^{-rx}. These are the factorial moments of Poisson(e^{-x}), which determine its distribution.

## Lower-support obstructions

The full number of addable outsiders can differ from Y'_q only if some outsider misses its five-distinct obstruction yet has a different collision after insertion. Any such collision involves j≤4 distinct old sites. Indeed any three-against-three equality that involves five distinct old sites and the outsider already has the five-site form; all other equality patterns have at most four old sites. For each j there are O(q^j) records across all outsiders. Specifying the old sites and one of finitely many signed roles determines the outsider after cancelling common occurrences, since its net coefficient is 1, 2 or 3, all invertible in the field.

Condition on the retention of the particular j old sites in such a record. Hyperedges of H_w disjoint from those sites are unaffected and still number |H_w|−O(q). Their Janson bound is O_x(q^{-3}), uniformly in the record. Consequently

    E[Y'_q−Y_q] ≤ O_x(q^{-3}) Σ_{j=1}^4 O((q p₀)^j) = o(1).

The probability of any difference tends to zero. Since the event of defining G is monotone in the selected sites, taking fixed x arbitrarily positive or negative also gives the multiplicative-threshold assertion.
