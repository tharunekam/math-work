# Weighted substitutions into bounded-size graph templates

This memo extends the finite scalar-construction obstruction for Erdős 77. The hypotheses below concern a graph assembled from blocks. The exact diagonal Ramsey limit and its value are open.

## The weighted clique capacities

Let T be a finite red/blue complete graph. Substitute a block at each vertex with red and blue clique bounds a_i,b_i and mass m_i. Edges between blocks have the colour of T. Put A=max_C Σ_{i∈C} a_i over red cliques and B=max_I Σ_{i∈I} b_i over blue cliques; singletons count in both colours. These are genuine upper bounds on monochromatic clique orders in the resulting graph. We choose strictly positive coordinates and write x_i=(a_i/A)(b_i/B). The empty template contributes zero mass. For i≠j, either a_i+a_j≤A or b_i+b_j≤B, whence x_i+x_j≤1. Also x_i≤1.

For any integer p≥1 with |T|≤2^p, Σ_i x_i^p≤1. If the largest coordinate m is at most 1/2 this follows by counting. Otherwise Σ_i x_i^p≤m^p+(2^p−1)(1−m)^p. The last convex function is at most one on [1/2,1] by its endpoint values. For the natural-number proof, use x^p+(2^p−1)y^p≤(x+y)^p for 0≤y≤x, derived by induction from (2y)^p≤(x+y)^p. The companion Lean source gives the two finite budgets with integer block sizes. Its native verdict is tracked separately.

Consequently the new mass divided by (AB)^p is at most the greatest child ratio m_i/(a_i b_i)^p. A lexicographic product multiplies this ratio. Both facts hold for all weights, irrespective of their extremal-graph origin. They extend the factor-list argument in JoinAndProductClosure.md for every fixed finite bound on the allowed template orders.

The pivot split used in that note is also constructive. Fix a nonempty block i and retain its red witness block, together with the blocks at its red neighbours in T. Red cliques using i lose at least one unit of weighted capacity. A red clique on the neighbours avoiding i could previously have included all a_i units from i, so it has weight at most A−a_i. The blue bound still holds. The analogous blue piece has caps (A,B−1). The two masses add up to at least the original mass minus one. Include the induced subtemplates among the allowed templates. This provides the same Pascal split as for the two-colour joins.

## Consequence for the oscillating scalar construction at a fixed template order

Fix M rows of actual Ramsey masses to preserve and a template bound t, with an integer p≥1 such that t≤2^p. Use the same corrected maximum-of-leaves construction and diagonal kernel F of the cited note. For any resulting expression of caps (n,n), its mass divided by n^(2p) is at most the product of the selected leaf densities m_j/(a_j b_j)^p, where both coordinate products are at most n. This follows by choosing a child of maximum density at each substitution and concatenating the lists at products. Factors of density at most one may be discarded. All remaining factors have a_j,b_j≥2, so there are at most log₂ n. Either there is one factor, or every factor has both coordinates at most n/2, and all but possibly one have a coordinate at most √n. The binomial upper bound on these latter factors gives exp(O(√n log² n)) combined contribution. Multiplication by n^(2p) does not affect this subexponential estimate for fixed p.

For a single factor with both dimensions ≥(1−δ)n the amplification n^(2p)/(a_j b_j)^p is at most (1−δ)^(-2p). The coordinatewise maximum of the donor corrections on the n-square is exp(o(n)). If one dimension is ≤(1−δ)n, its smaller binomial coefficient is at most (1−δ)^i binom(n,i) for the term of degree i. Diagonal terms with i≤ηn are exp(o_η(1)n) by the elementary binomial entropy bound. The remaining terms lose exp(−c_δ,η n). The attenuation at the smaller coordinate may be stronger or weaker than at n; its total maximum ratio across the n-square is exp(o(n)) by the sparse thresholds used in the original kernel. Thus this second case, as well as the many-factor case, is negligible relative to F(n,n). Taking n→∞ first, then δ↓0, the closed mass divided by F(n,n) tends to one. The strict proportional-profile comparison and oscillating diagonal rates survive. Since all operations are genuine graph operations, the prescribed finite set of entire actual Ramsey rows remains exact. The stronger density-one fixed-row transfer for unrestricted a in the two-join argument used the linear area budget; we make no such assertion for general templates here.

## The sharp leading growth of the universal exponent

Let P(t) be the infimum of real p≥1 for which every red/blue graph template of order at most t satisfies Σ_i x_i^p≤1 for every set of positive real block sizes. Then, as t→∞,

                 P(t) ∼ log(t)/(2 log log(t)).

Here log denotes the natural logarithm. The claim is about weighted template capacities. The following elementary argument proves it without presupposing an asymptotic diagonal Ramsey base.

Normalize a_i,b_i so that A=B=1. At a threshold 0<u<1, consider heavy vertices satisfying a_i b_i≥u. Group them into intervals [2^h u,2^(h+1)u) according to a_i, with the last interval including its possible terminal value 1. There are at most 1+ceil(log₂(1/u)) groups. In one group, a red clique has order at most 1/(2^h u), while a blue clique has order at most 2^(h+1), because b_i≥u/a_i. Their actual maximum orders c,d have cd≤2/u. The Erdős–Szekeres binomial bound on off-diagonal Ramsey numbers gives group size <binom(c+d,c). Vandermonde and the exponential series give an elementary uniform estimate:

  binom(c+d,c) = Σ_i binom(c,i)binom(d,i)
                ≤ Σ_i (cd)^i/(i!)²
                ≤ exp(2√(cd)).

Thus H(u), the number of heavy vertices, is at most (1+ceil(log₂(1/u)))exp(2√(2/u)). Remove a vertex attaining m=max x_i. Every remaining x_i≤min(1/2,1−m). For any p≥2,

  Σ_{i≠max} x_i^(p−1) ≤ 2^(1−p) H(u)+t u^(p−1).

With u=(8/p)² and p>8, the first term is O(log(p) exp((√2/4−log 2)p)), hence tends to zero. The second tends to zero for p=(1+ε)log(t)/(2log log(t)) for every fixed ε>0, since its logarithm is log(t)−2(p−1)log(p/8). Eventually their sum is at most one. Multiplying by 1−m and adding the largest term gives Σ_i x_i^p≤m^p+1−m≤1.

For the converse use the classical Erdős first-moment construction. In the fair independent two-colouring on t vertices the expected total number of red/blue K_s is at most 2 t^s 2^(−s(s−1)/2). For s=ceil(3log₂ t)+3 this is <1 for sufficiently large t. A realization has both maximum clique orders at most s. With unit block coordinates, x_i=1/(ω(T)α(T))≥1/s². The universal inequality therefore forces t/s^(2p)≤1, or p≥log(t)/(2log s). As log s=log log t+O(1), this matches the upper bound. The proof addresses only the leading constant. It does not identify the sharp exponent for each finite t.

## Reproducible finite experiment

Run `node verify_bounded_template_budget.mjs`. Its deterministic output is template_budget_census.json. The program constructs every labelled graph of order 1 through 5 and tests all assignments a_i,b_i∈{1,2}; it obtains both weighted capacities by literal enumeration of all monochromatic vertex subsets. All 1,065,508 assignments satisfy the integer budget p=ceil(log₂ |T|). For |T|=1 the reported test permits p=0 and both sides equal one. Exactly 12 labelled order-five templates violate the linear budget with unit weights, the twelve labellings of C₅; each other order-five template satisfies the linear budget for every assignment in this census. There are 1,188 weighted linear failures, and no quadratic failures in the tested range. These finite tests and the general arguments have distinct scopes.

## Relation to the weighted Ramsey theorem of Fox, Grinshpun and Pach

Lemma 4.2 of Jacob Fox, Andrey Grinshpun and János Pach, *The Erdős–Hajnal conjecture for rainbow triangles*, treats exactly the pair of vertex weights used in the product capacities above. It proves A B ≥ (min_i a_i b_i)(log₂ t)^2/32 for t sufficiently large, by dyadically grouping the weights and applying an unweighted Ramsey product estimate. Applied on the heavy subset x_i≥u, this directly gives H(u)≤exp(O(1/√u)), the scale used in the exponent argument above. We retain the explicit self-contained elementary estimate for its displayed constants. The dyadic weighted Ramsey mechanism is established prior work. The single-weight, sharp-profile comparison and the finite quartet argument have different statements. See the authors’ §4 at https://arxiv.org/abs/1303.2951 and https://math.nyu.edu/~pach/publications/gallaicoloring031113.pdf.
