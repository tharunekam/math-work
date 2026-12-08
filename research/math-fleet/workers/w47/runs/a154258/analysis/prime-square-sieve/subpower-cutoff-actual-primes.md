# From logarithmic roughness to an arbitrary subpower cutoff on actual prime roots

Let Z=Z(X) tend to infinity with log Z=o(log X). Put K=log X and h=K/log Z, so h→∞. For every function ω(X)→∞, all but a vanishing fraction of root primes m∈(X,2X] have the following property for all but a vanishing fraction of their eligible distinct original offsets u=F_i+F_j²≤2m, for every supplied representation. There are at least h²/ω(X) distinct admissible competing odd numbers r=m²+u−F_s−F_t², all strictly between the adjacent squares, different from m², and all without any prime factor ≤Z. In particular one may take Z=X^(1/h) for *any* h tending to infinity with log X/h tending to infinity, and obtain a diverging number of competing residuals with at most (2+o(1))h prime factors counted with multiplicity. For a diverging count choose, for example, ω=h. This statement does not imply primality.

The preceding logarithmic-cutoff paper (commit b932d3b5f1fd36287ae9bb9f4565a4df2720affa) constructs the positive random variable W_∞ for every profinite limit of the original pair. The present proof has two additional ingredients: a distinction between diagonal and unequal competing shifts, and a uniform comparison of finitely many moments on actual prime roots using Bombieri–Vinogradov.

## All subpower cutoffs in the independent-root model

Use the same separated competing rectangle, of size N≍K², and baseline cylinder C. Normalizations of probabilities are relative to the whole rectangle. Write a,b for two index pairs, V_a,V_b for their shifts, and U for the supplied shift. If a≠b, the shifts are distinct and 0<|d|=|V_a−V_b|≤O(X). At prime q the joint normalized multiplier has expectation

    L_q(a,b) = (1−g_a−g_b+g_intersection)/[(1−g_a)(1−g_b)],

where g_a,g_b≤2/(q−1), and g_intersection=0 unless q divides d. For q sufficiently large L_q=1+O(q^(−2)) off divisors of d, and L_q=1+O(q^(−1)) on its divisors. For T=K²,

    Σ_(q>T, q|d) 1/q ≤ log|d|/[T log T] ≪ 1/(K log K).

Hence for every unequal pair and every Z≥T the product of the L_q over T<q≤Z is 1+O(1/K) uniformly, regardless of X, the supplied pair or the two competing pairs. For a=b the exact normalized second moment is ∏_(q≤Z)(1−g_a)^(−1)≪(log(2Z))². The diagonal thus contributes O((log Z)²/K²)=o(1) in the averaged second moment. For pairs in C the protected baseline causes no loss in these bounds.

Up to T the finite-rectangle martingale square-increment estimate from the previous paper is O(R^(−1/4)+(log(2T))⁵/K) from any fixed R through T. The full second moment at T is uniformly bounded. Multiplying each off-diagonal term by 1+O(1/K) and bounding the diagonal at the two cutoffs implies that for the independent unit vectors

    E|W_Z−W_R|² ≪ R^(−1/4)+(log(2T))⁵/K+1/K+(log(2Z))²/K².

Here use martingale orthogonality for R≤Z; if Z<T use the previous finite-rectangle bound directly. The estimate is uniform in the original supplied pair. Its diagonal term is what permits the range log Z=o(log X).

## Uniform joint sieving of actual prime roots

Let M=π(2X)−π(X), D=⌊X^(1/3)⌋ and S=log D/log(2Z). For any two competing pairs in C, choose at each q≤Z an excluded set of at most four nonzero residue classes for m: the union of either or both of the two quadratic-root lists, as specified by the desired moment. At baseline primes and beyond an individual cutoff the corresponding forbidden list is empty. This covers moments W_Z², W_R² and W_Z W_R, including unequal cutoff lists and coincident candidates. Let ν(q) be the cardinality of the union and g(q)=ν(q)/(q−1). All nonempty lists occur at q>y₀, with y₀>5. Uniformly over all these choices,

    ∏_(w≤q<z) (1−g(q))^(−1) ≤ C (log z/log w)^4,  2≤w≤z,

by Mertens' theorem, since ν≤4. For each squarefree d≤D the root primes in the intersection of the named events occupy exactly ∏_(q|d)ν(q) reduced residue classes modulo d by CRT. Write E(d) for the maximum absolute error of the dyadic prime count in a reduced class relative to M/φ(d). The deviation of this intersection count from M∏_(q|d)g(q) is bounded by 4^ω(d) E(d), even if a choice depends on X or on the original and competing index pairs.

For every A>0, Σ_(d≤D)4^ω(d)E(d) ≪_A X/(log X)^A. Indeed Bombieri–Vinogradov in the prime-counting form bounds ΣE(d) with an arbitrary logarithmic saving at D=X^(1/3). Equivalently use its maximal von Mangoldt form, partial summation, and the ordinary prime number theorem to center at M/φ(d). Interval Brun–Titchmarsh at these moduli gives E(d)≪X/(φ(d)log X). Apply Cauchy–Schwarz to the sum with factors √E(d) and 4^ω(d)√E(d). The weighted second sum is controlled by Σ_(d≤D, squarefree)16^ω(d)/φ(d)≤∏_(q≤D)(1+16/(q−1))≪(log D)^16. Only squarefree d are needed; for general d the same bound up to an absolute factor follows by summing the local prime powers. Increasing the original Bombieri–Vinogradov saving absorbs this fixed cost.

Apply the combinatorial fundamental lemma with dimension four, these local bad sets, and level D. In particular, any one of our single or joint survival probabilities, under the uniformly sampled actual root primes, has the form

    [∏_(q≤Z)(1−g(q))] (1+O(e^(−S))) + O_A((log X)^(−A)).

All constants except the chosen A are uniform and absolute here. An endpoint shift between q≤Z and q<z can be handled with z=⌊Z⌋+1. For nonnegative integer sequences in the usual divisibility formulation, assign each root m the squarefree product of those q≤Z at which its test fails and use the frequency of that product as the sieve sequence. This also permits different lists at different cutoffs. Since Z=X^o(1), the required level condition D≥z^9 holds eventually, and S→∞. The main-term product is exactly the independent-unit joint survival probability.

## Moment comparison and the original domain

Multiply the last estimate by the deterministic reciprocals of the individual survival probabilities in W_R and W_Z, and average over the relevant indices. Pointwise these normalizers have product O((log(2Z))⁴), so the absolute Bombieri–Vinogradov remainder is still o(1). The fundamental-lemma error is *relative*. After averaging, it is O(e^(−S)) times the corresponding normalized independent-model moment. Those moments are uniformly bounded by the preceding second-moment estimate and Cauchy–Schwarz. This order of operations matters when S grows arbitrarily slowly. It gives for prime roots

    E_prime |W_Z−W_R|² ≤ C R^(−1/4)+o(1)

for each fixed R as X increases, uniformly in i,j. For a fixed R the root vector modulo ∏_(q≤R)q converges to independent uniform units by the prime number theorem in fixed arithmetic progressions. In any sequence of original indices extract a subsequence converging to a profinite pair I,J; finite-rectangle index averages converge at fixed R on each of the finitely many root residues. First fix R large, then take X large. The displayed square bound and the Haar L² tail in the previous paper show that W_Z under actual prime roots converges in distribution along this subsequence to the strictly positive W_∞(I,J). Consequently for every b_X→0 the probability W_Z≤b_X tends to zero uniformly in all supplied indices. This step compares finite low-dimensional laws and the first two joint moments; no equidistribution modulo the primorial through Z is required.

Each surviving term is ≤C(log(2Z))², and the integer rectangle has ≍K² distinct competing shifts. Therefore we obtain the displayed h²/ω bound, after absorbing constants in the arbitrary loss, removing the single possible equality V=U, and if necessary working with a slower divergent loss so the retained count itself diverges. Period parity and the adjacent-square inequalities are inherited from the previous proof. The deterministic O(K²) bounding box on original representations, and the ≫K² eligible distinct offsets per root, give the two successive density-one quantifiers and the assertion for every representation of the retained offsets by Markov and charging.

## Fixed accuracy

Given ε>0 there are constants δ(ε)>0 and an integer B(ε) with the following property for all large X. At least a 1−ε fraction of root primes have, for at least a 1−ε fraction of the eligible distinct offsets, a competing residual whose prime factors all exceed X^δ and whose number of prime factors with multiplicity is at most B. One proof uses a diagonal contradiction based on the already proved statement for all functions h→∞. If the fixed-accuracy claim fails for δ=1/k on arbitrarily large X for every sufficiently large k, select an increasing sequence X_k of such failures growing faster than exp(k²) and define a step function h(X) tending to infinity with h(X_k)=k. At X_k the subpower conclusion with ω=h yields arbitrarily many eligible candidates rough past X_k^(1/k), contradicting failure of the two accuracy levels. For a fixed δ take B=ceil(3/δ) using r<(2X+1)². This corollary gives no fixed universal prime-factor bound with density one.

## Sources and verification status

* T. Tao and J. Teräväinen, “Quantitative bounds for Gowers uniformity of the Möbius and von Mangoldt functions”, Lemma 5.1, equations (5.1)–(5.2) and the stated conclusion. https://www.utupub.fi/server/api/core/bitstreams/8b6b144a-c064-4a7b-8b57-ed10ecf691d9/content
* T. Tao, *254A, Notes 4: Some sieve theory*, Corollary 19, gives the fundamental lemma directly for specified local sets. https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/
* K. Kedlaya, *18.785 analytic number theory*, “The Bombieri–Vinogradov theorem (statement)”, Theorem 1. https://kskedlaya.org/18.785/bombieri.pdf
* The prime-counting and interval Brun–Titchmarsh references are in the adaptive and Haar arguments linked above.

The proof here is analytic mathematics and uses classical published theorems. The new full density statement is not a registered Lean submission. It leaves the exact prime requirement and the exceptional inputs open.
