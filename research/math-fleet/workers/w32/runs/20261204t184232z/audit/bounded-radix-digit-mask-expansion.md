# Bounded-radix multiscale sets: an actual-distance test, including irregularly trimmed digit sets

Erdős 661, worker w32. Ordinary proof, not a Lean checker receipt. This is a way of testing proposals that replace a full color in an unbalanced construction by a sparse multiscale color. It does not rule out arbitrary sparse configurations.

## Quantitative product-set theorem

Fix an integer q≥2 and t digit positions. At position j let D_j be any nonempty subset of {0,…,q−1}² of affine rank r_j∈{0,1,2}, and let P=Σ_{0≤j<t}q^jD_j in Z². Digit decoding is unique and |P|=∏|D_j|. Let A⊂P, |A|=n≥1, and α=n/|P|. For every ε>0 there exists an integer k=k(q,ε)≥1, independent of t and of all the masks, such that

    |kA| ≥ αᵏ exp(−εt) q^(Σⱼ rⱼ).

Here kA is the sum of k copies of A. Consequently for EVERY n-element set B in the same additive group (also in any abelian group into which the configuration embeds),

    |A−B| ≥ n [αᵏ exp(−εt) q^(Σⱼ rⱼ) / n]^(1/k).

The set B need not have any digit structure, or even small diameter, for the additive statement.

## Uniform local packets

There are finitely many possible digit alphabets. Choose the same positive integer M for all of them. For rank two, take three digits u,u+v,u+w with nonzero determinant. A common multiple of all |det(v,w)| ensures M e₁ and M e₂ are in Zv+Zw. For rank one, take a difference h v where v is primitive, and also make M a multiple of each such |h|. Define E_D to be the q×q standard index square in rank two, {0,…,q−1}v in rank one, and {0} in rank zero. For some common k₀ and an alphabet-dependent translation b_D,

    b_D + M E_D ⊂ k₀D.

Indeed express the finitely many grid elements using integer coefficients of v,w (using h v in rank one); add fixed offsets so every coefficient is nonnegative and increase k₀ to cover the largest coefficient sum, padding with u. All translations and packet bounds can be chosen at once because q is fixed.

The law of the sum of k₀ independent uniform D-digits dominates θ times the uniform law on b_D+M E_D, with a single θ>0 valid for all D. Each point has at least one representation, of probability ≥|D|^{-k₀}, and only finitely many D occur. Taking θ smaller if necessary makes this a genuine mixture with a residual probability distribution, without any requirement that the points have equal total multiplicities.

## Repetition, carries and trimming

Take h independent packets at each digit position, k=hk₀. Generate each packet from its mixture by an independent Bernoulli(θ) flag. The chance at a particular level of at least one distinguished packet is p=1−(1−θ)^h. Reveal the flags. At each successful level retain the first distinguished packet, and condition on all other packet values. These remaining random packets are independent uniform translates of M E_{D_j}. The sum of their scaled digits is uniform on exactly q^{Σ_{j successful}r_j} distinct values: subtract the fixed translations, divide by M, and decode at the least differing position modulo q. A primitive vector gives q different residues even for composite q, by Bézout; the rank-two standard square does the same in both coordinates. Missing levels and possible carries from arbitrary other packets have no effect since those packets were conditioned to fixed shifts. The sum of all k independent uniform P-points thus has maximal atom at most

    ∏ⱼ(1−p+p q^(−rⱼ)) ≤ q^(−Σⱼ rⱼ) [1+(1−p)(q²−1)]ᵗ.

Choose h so the bracket is ≤exp(ε). The event that each of these k points belongs to A has probability α^k and implies that the total is in kA. This proves the bound even for correlated trimming across all digits. Finally choose a nonempty X⊂−B minimizing |X+A|/|X|. The Petridis sumset inequality gives |X+kA|≤(|A−B|/n)^k |X| (see the elementary induction in the worker's note on bounded normalized norm diameter, or Petridis, New proofs of Plünnecke-type estimates for product sets in groups, https://arxiv.org/abs/1101.3507). Since |X+kA|≥|kA| and |X|≤n, rearrangement gives the asserted bound.

## From vector differences to the complete Euclidean palette

Suppose the two integer index sets are drawn in a common planar mesh by an arbitrary invertible real linear map Φ, allowing an arbitrary relative physical shift τ. Let their coordinates after separate integer translations be bounded by T in absolute value. For the set S of distinct index differences, ALL fibers of the map z↦|Φz+τ|² on S have size T^{o(1)} uniformly as T→∞, independent of Φ and τ. Specifically the bound is exp(O(log(2T)/loglog(3T))), with absolute constants (enlarged for small T). If no fiber contains five points this is immediate. Otherwise its positive-radius ellipse through five integer points has a unique real conic equation up to scale. The coefficient vector of signed integral minors has size O(T⁸); uniqueness follows by pulling back to the circle, where a degree-two trigonometric polynomial with five distinct zeros vanishes identically. Its quadratic part gives a positive integral form Q=ax²+bxy+cy², and its linear part fixes the rational center by Cramer, all data of polynomial height. In the imaginary quadratic field K=Q(√(b²−4ac)), the map (x,y)↦2a x+(b+√(b²−4ac))y realizes a fixed multiple of Q as a norm. Clearing the fixed center denominator realizes every fiber as a subset of elements of O_K of a single positive integer norm m≤T^C for an absolute C. Each such fiber has size at most 6τ(m), by ideal factorization (at most e+1 choices above p^e and at most six unit multiples of a generator). Norm zero contributes at most one vector. The elementary uniform divisor bound gives the estimate. The five points are distinct *difference vectors*, all on one shell: this argument does not require five edges at a common pin. See also the previously reviewed common-mesh proof for explicit coefficient heights.

Thus if n=exp(Θ(t)), log(1/α)=o(t), and log(q^{Σr_j}/n)≥c t for some fixed c>0, choose ε<c/2. Every equally large opposite color in a translate of the same mesh, of index diameter exp(O(t)), gives at least n^{1+η} actual cross distances for some η>0 at all sufficiently large t. Here q,c and the growth/diameter constants are fixed, and the mesh and relative shift may vary with t. The change from |A−B| to actual distances loses only exp(o(t)).

## Bounded blocks and what remains

A bounded group of L successive base-q positions may be viewed as one digit in base q^L, with its full block digit set. For fixed L this gives the same theorem at block scale. In particular for a fixed periodic digit product with at least two independent directions per period, take a period as a digit. If it has strictly fewer than q^{2L} words, any subexponential-density trimming has a power-sized palette against an equally large, polynomial-index-height opposite color on the same mesh. If it has q^{2L} words, the period digit set is the entire q^L-square; the separately proved dense-grid result applies to fixed positive density, but DOES NOT automatically apply to arbitrary subexponential-density trimming. A collinear period lies on a line up to translation, and a pin has at least n/2 distances. Independent index meshes, digit bases tending to infinity, genuinely exponentially sparse selections, and sequences of digit profiles with no fixed-block deficit are not excluded by the power-growth theorem. No little-o construction follows from it.
