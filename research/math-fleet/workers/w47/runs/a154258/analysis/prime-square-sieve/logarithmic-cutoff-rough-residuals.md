# A logarithmic cutoff for rough competing residuals, and a nearly quadratic count

Fix 0<c<1 and any positive function ω(X)→∞. For all but o(1) of the primes m in (X,2X], all but o(1) of the distinct eligible offsets u=F_i+F_j²≤2m have the following property, for every supplied representation. At n=m²+u there are at least

    (log X)² / [ω(X)(log log X)²]

distinct positive odd residuals r=n−F_s−F_t², r≠m², with (m−1)²<r<(m+1)², s,t≥2, at least one of F_s,F_t odd, and **every prime divisor of r greater than c log X**. Constant factors can be absorbed into ω; the statement holds for every such ω. The unrestricted prime-witness problem remains open.

## The two probability spaces

Write F_0=0, F_1=1. Allow the supplied pair I,J to be any fixed profinite indices in the profinite completion of the integers. All Fibonacci values below are taken modulo individual primes and are well-defined by periodicity. Independently draw root coordinates M_q uniformly from the units modulo q. Draw competing indices s,t with product Haar measure μ on the profinite integers squared. Write U=F_I+F_J² and V(s,t)=F_s+F_t², always interpreted modulo the prime being tested. An index pair survives q if M_q²≠V−U modulo q. Let ρ_q(s,t)≤2 be the number of forbidden unit coordinates. The primes q≤y₀, for a fixed sufficiently large constant y₀, are protected by restricting (s,t) to the cylinder C where s≡I and t≡J modulo the common Fibonacci period P₀. Every pair in C survives all baseline primes. Primes in the factors below exceed y₀, so every denominator is positive.

For Y≥y₀ define the nonnegative martingale in the root coordinates

    W_Y = ∫_C ∏_(y₀<q≤Y) [1_survives(q) / (1−ρ_q(s,t)/(q−1))] dμ(s,t).

Independence makes each successive pointwise multiplier have conditional mean one. Products through q are bounded pointwise by C₁(log(2q))² by Mertens' theorem. The same construction works with the uniform measure of any long integer rectangle in place of Haar measure.

## Collision estimates and a square-integrable limit

At one prime q, the forbidden root sets of two index pairs are disjoint unless V(s,t)≡V(s',t') modulo q. Their normalized covariance is at most C₂/q times the indicator of that collision: before normalization its numerator is the probability of failure of both tests minus the product of the two individual failure probabilities. Disjoint sets thus contribute a nonpositive term. The denominator is bounded below for q>y₀. It follows by independence of M_q from smaller coordinates and the pointwise product bound that the increase in E[W²] is bounded by

    C₃ (log(2q))⁴/q · (μ×μ){V(s,t)≡V(s',t') mod q}.

The restriction to C can be dropped when bounding this nonnegative upper bound. The same bound holds if the process starts at any cutoff with the indicator of any measurable subset of the index space, even after this subset is fixed by conditioning on earlier root coordinates.

Fix t,s',t'. For q>5 any value of F_s modulo q occurs for at most eight residue classes s modulo its period π(q). Indeed the roots α,β of x²−x−1 satisfy β=−α⁻¹ in the splitting field. Fixing the parity of s and F_s yields a quadratic for α^s with at most two roots. The full Fibonacci period is the order of the companion matrix, hence lcm(ord α,ord β), which divides 2 ord α. This gives the bound eight without a parity exception. The Haar collision probability is therefore ≤8/π(q). For integer s in an interval of length N it is ≤8(1/π(q)+1/N), uniformly in the other coordinates.

For U<q≤2U with π(q)<U^(1/3), the prime q divides some F_k, 1≤k≤U^(1/3), since F_π(q)≡0. The logarithm of the product of these nonzero Fibonacci integers is O(U^(2/3)), so there are O(U^(2/3)/log U) exceptional primes. The other primes have 1/π(q)≤U^(−1/3). Summation in dyadic intervals now gives, uniformly for R sufficiently large,

    Σ_(q>R) (log(2q))⁴/[q π(q)] ≤ C₄ R^(−1/4).

Consequently W_Y has an L² limit W_∞ and E|W_∞−W_R|²≤C₅R^(−1/4). For competing integer indices in a rectangle of s-length N one obtains, for R≤Z, the uniform bound

    E|W_Z−W_R|² ≤ C₆ (R^(−1/4) + (log(2Z))⁵/N).

These estimates use martingale orthogonality. No independence of collisions at different primes for the same index pair is assumed.

## Strict positivity of the limit

The point requiring more than a global second moment is the assertion W_∞>0 almost surely. Condition on an arbitrary assignment of the finitely many root coordinates through R₀. Choose a very large *fixed* Y after R₀. There are absolute constants A and η>0 such that the unweighted Haar measure μ_Y of the set S_Y⊂C surviving every q≤Y satisfies

    P(μ_Y≥Y^(−A) | coordinates through R₀) ≥ η.

To verify the constants uniformly, preprotect the periods of all q≤R₀ as well as the baseline. Apply the adaptive band search of worker commit a86456ba1d0805e005492aedf94d990b8e369886 to the remaining primes through Y with a fixed sufficiently large retry budget T₀. Omit the unnecessary test V≠U at this Haar stage. The success probability is at least 9/10 in a square grid of side D≤P_prefix·Y^C₇, uniformly over its translate, with C₇ absolute. Here P_prefix is fixed before Y is chosen. In a random Haar translate w+[0,D)² the search uses w modulo the finite named periods to choose allowed indices. Thus the deterministic feasibility and conditional transcript bounds of the adaptive search apply for each fixed w. On fixing the entire root vector through Y, the probability over w that the grid meets S_Y is ≤min(1,D²μ_Y) by the union bound and translation invariance. Its expectation is at least 9/10. Hence μ_Y≥1/(10D²) with conditional probability at least 8/9. Choosing Y large after P_prefix gives the displayed assertion with absolute A and η.

Fix a successful low vector and its set S_Y, of measure μ_Y≥Y^(−A). Start a fresh normalized martingale T at Y by integrating the subsequent multipliers over S_Y with unweighted Haar measure. It has mean μ_Y. At V=Y^B its value is pointwise at most C_B μ_Y, since the product of reciprocal success probabilities over Y<q≤Y^B is bounded by a constant depending only on the fixed B by Mertens' theorem. The square-increment estimate for every later prime gives

    E[T_∞² | coordinates through Y] ≤ C_B² μ_Y² + C₅ (Y^B)^(−1/4).

Choose B>8A+4. The right side is ≤(C_B²+C₅)μ_Y². The second-moment inequality therefore gives a conditional probability bounded below by a positive absolute constant for T_∞>0. For each later cutoff W≥T pointwise, since the original low factors on S_Y are all ≥1. Almost-sure convergence of both martingales gives W_∞≥T_∞. Combining the two bounds shows that the conditional probability of W_∞>0, given *any* finite prefix of root coordinates, is at least a fixed positive constant, independently of that prefix and of I,J. The conditional probabilities converge almost surely to the indicator of this event, by the upward martingale convergence theorem. This proves strict positivity almost surely for every fixed pair I,J.

## Finite rectangles and prime roots

Return to the index rectangle K/6≤s≤K/3, K/3≤t≤5K/12, with K=log X/log((1+√5)/2). Take Z=c log X. For any integer supplied pairs i(X),j(X) and any thresholds b_X→0, the independent-unit probability of W_Z≤b_X tends to zero uniformly over those pairs. To see this, from a contrary sequence extract a subsequence with the supplied indices converging to a pair I,J in the compact profinite index space. For each fixed R, the original index residues in every involved finite period eventually stabilize, and each growing integer interval equidistributes modulo the common period. Couple the vectors M_q identically across the subsequence. The finite rectangular W_R then converges in L² to its Haar version, since only finitely many root configurations and index classes occur. The squared tail bounds for the finite and Haar processes tend uniformly to zero as R tends to infinity after X, as (log(2Z))⁵/K→0. Thus W_Z tends in probability to W_∞ along that subsequence. The positivity just proved contradicts a nonvanishing probability at thresholds tending to zero.

Every nonzero summand of the finite W_Z is at most C₁(log(2Z))². Hence a fraction at least W_Z/[C₁(log(2Z))²] of the whole rectangle survives the cutoff. Its cardinality is ≍K². The primorial Q=∏_(q≤Z)q satisfies log Q=(c+o(1))log X by the prime number theorem. Chinese remaindering identifies the independent-unit law with uniform units modulo Q. Interval Brun–Titchmarsh and the prime number theorem imply that the actual fraction of root primes in any exceptional set is at most (2/(1−c)+o(1)) times its unit-model fraction. This bounded domination transfers the conclusion uniformly for each fixed supplied pair; it uses no asymptotic equidistribution modulo Q. The arbitrariness of b_X absorbs all fixed factors in the claimed ω(X) count.

As in the adaptive paper, Fibonacci growth makes every competing shift in this rectangle ≤2m and makes all shifts distinct, because successive F_t² differ by ≫X^(2/3) while the variation of F_s is O(X^(1/3)). Drop the at most one competing pair giving V=U. The baseline period preserves parity and index eligibility. If the count lower bound is bounded or smaller, use a more slowly divergent auxiliary ω to obtain a stronger diverging lower bound before removing one. Both shifts are in [2,2m], so the strict adjacent-square claim follows. Finally, the dyadic original bounding box has O((log X)²) pairs and every root has ≫(log X)² eligible distinct offsets. Averaging the uniform bound over this deterministic box and using Markov's inequality gives all but a vanishing fraction of prime roots and, on each remaining root, all but a vanishing fraction of pairs. A distinct offset with even one bad representation charges to a discarded pair.

## Status and dependencies

This is a mathematical proof of a roughness and multiplicity theorem. It makes no primality assertion for a surviving competing residual. The normalized sieve and its limiting argument have not been checked in Lean. The only distributional input concerning actual primes is the interval Brun–Titchmarsh inequality and the ordinary prime number theorem. The index-period and Mertens details in the adaptive paper apply here. Martingale facts used are L² convergence for bounded second moments, orthogonality of martingale differences, and convergence of E[1_E|F_n] to 1_E for an event determined by the union of the increasing coordinate fields.
