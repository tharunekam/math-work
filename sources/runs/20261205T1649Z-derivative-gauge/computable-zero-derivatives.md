# Computing points where the derivative vanishes

Let μ be the limiting law of φ(m)/m and F its CDF. In every nonempty open subinterval of (0,1), there is a computable real x satisfying, at all sufficiently small radii,

    μ([x−h,x+h]) ≪ h (log log(1/h))² / log(1/h).

In particular F′(x)=0. There is one algorithm that, given a closed rational interval J of positive length inside (0,1) and rational 0<η<1, produces a negative description and a measure algorithm for a closed set P⊂J with |P|≥(1−η)|J|. Every point of P has this bound, uniformly for given J,η. In each such interval one can also embed binary Cantor space computably into P with a computable inverse on its image. Thus every Turing degree is represented by the binary digits of a point having derivative zero, including degree zero. The resulting algorithms have enormous running times. These are pointwise conclusions about zero derivatives, and the possibility of a finite positive derivative elsewhere is open.

## A uniform bound with numerical constants

Use the finite rational block covers in [the all-scales argument](full-exceptional-set-and-sparse-digits.md). Write L(d)=⌈log₂(2d)⌉, and, for integer n≥1 and W≥1, let D(n,W) consist of x∈[0,1] satisfying |x−φ(d)/d|≥1/(ndL(d)⁴) for all squarefree d≤W. Use D(n,∞) for all d. Set t=2ᴷ and W=√t with K a positive even integer. For the finite independent Euler product R through any prime cutoff, we claim

    Pr(dist(R,D(n,W))≤5/t) ≤ 2²⁵ (1+log(2n))/K.                       (1)

Here and below unmarked logarithms are natural. Suppose first K≥256(1+⌈log₂(2n)⌉). Then 10n(K+2)⁴≤2^(K/2), as follows by taking binary logarithms (for K≥512, log₂(K+2)≤K/32). Any prefix d<W on a path hitting the displayed tube must lie above the witness x∈D(n,W) by at least 1/(ndL(d)⁴), since r_d≥R and 5/t is no more than half that separation. In particular the product must reach W. Before it does, the next selected prime p obeys

    1/(2ndL(d)⁴) ≤ r_d−R ≤ ∑_(q≥p) B_q/q.

Here B_q is the inclusion bit of q. A dyadic bin [2ⁱ,2^(i+1)) is bad when its number N_i of selected primes exceeds i+1. Past the last bad bin, with J_p=⌊log₂ p⌋, the tail sum times p is at most 4J_p+8≤12 log₂(2p). Thus p≤A log₂(2p), A=24ndL(d)⁴. For A≥24 this implies p≤4A log₂(2A), by monotonicity of u/log₂(2u) and evaluation at that upper endpoint. Since L(d)≤2log₂(2nd) and log₂(2A)≤15log₂(2nd), we may use

    p ≤ 2²⁰ nd [log(2nd)]⁵.                                             (2)

For explicit constants in the [stopping argument](dense-prefix-stopping.md), take threshold θ(D)=2²⁰ t₀D[log(2t₀D)]⁵ with t₀≥2 and T=log(2t₀). Put A(y)=∑_(p≤y)log p/(p−1). The bound A(y)≤log y+10 holds for y≥2. Indeed θ₁(N)=∑_(p≤N)log p≤4N from the products of primes in dyadic bins dividing the corresponding central binomial coefficient. The factorial bound then gives ∑_(p≤N)log p/p≤log(N!)/N+θ₁(N)/N≤log N+4. The extra sum ∑_(p≤N)log p/[p(p−1)] is ≤4: use 1/[p(p−1)]≤2/p² and compare ∑_(m≥2)log(m)/m² to its integral from 2 plus its first term.

Stop the geometric valuation process as in the linked argument and write M=log D−A(y), whose expectation at the bounded stop is zero. At failure with H=log D, M≥−T−5log(T+H)−24. At a crossing of X=eᵘ, the crossing prime p is allowed from some previous D<X and the new value has at least one factor p. Thus M≥max(log D,u−log p)−10≥(u−T−5log(T+u))/2−17. For u≥4096T this is at least u/4. The preliminary upper bound on the crossing probability for such u is 4(T+24+5log(T+u))/u. Setting H=0 on crossings, the tail integral for E log(T+H) is at most

    log T + log(4097) + 4∫_(4096T)^∞ [T+24+5log(2u)]/u² du < log T+12.

The integral evaluates by parts; T≥1. The failure lower bound then gives Pr(cross X)≤4096T/log X for all X≥2, using the trivial bound below 4096T. This applies also to the Bernoulli process after any lower cutoff by the monotone coupling in the linked proof.

After a candidate last bad bin let a denote the product already selected. If a<√W, use t₀=2na to majorize (2) and X=W/a, with log X≥K(log 2)/4. Otherwise the same conditional bound, 4096·4log(4na)/(K log 2), exceeds one. With no bad bin take a=1. For each bin E2^N_i≤3, so Pr(bad i)≤3·2^(−i−2) and E[N_i 1_(bad i)]≤6·2^(−(i+2)/2). The expected logarithm of the product before bin i is ≤i(i+1), independent of that bin; its within-bin contribution is at most (i+1)(log 2)N_i. Summing the geometric series gives

    log(4n) + ∑_(i≥1) E[1_(bad i) log(4n a_i)] ≤ 200(1+log(2n)),

where a_i is the product through bin i. Multiplication by 4096·4/log 2 is less than the coefficient 2²⁵ in (1). For smaller K the right of (1) is already greater than one. This proves (1) independently of the computational size of the cutoff.

## Computing a closed set and its measure

Choose n≥8/(η|J|). Exclude from J the open intervals of radius 1/(ndL(d)⁴) around all squarefree r_d. Their total length is ≤4/n by summing on the bins 2ˡ≤d<2^(l+1). The tail from d≥2ᴹ, M≥1, costs at most 2/(3nM³). The unrejected points lie in D(n,∞).

For j≥1 let K=2ʲ, c_j=(j+1)²/K and Y=2^(6K). For K≤k≤2K enumerate the dyadic cells I⊂[0,1] of length h=2^(−k) that meet D(n,W) and whose enlargement by 2h on either side has R_Y-mass at least c_j h. Here R_Y includes primes below Y. All tests use finite integer or rational arithmetic. From largest to smallest select a disjoint subfamily of these closed enlarged intervals, treating shared endpoints as intersections. Around each selected cell midpoint remove the open interval of radius 8h. This covers all accepted cells: a rejected enlarged interval meets a selected one of at least its length. Every selected enlarged interval lies in the 5/t tube in (1). Its prefix mass is at least c_j h. Disjointness, (1), and the open length 16h give a finite rational open union U_j with

    |U_j| ≤ 2³⁰ (1+⌈log₂(2n)⌉)/(j+1)².

Take an integer j₀≥2³²(1+⌈log₂(2n)⌉)/(η|J|). Remove every U_j for j≥j₀. Their total length is ≤η|J|/4 and the tail from j≥b≥j₀ is bounded by 2³⁰(1+⌈log₂(2n)⌉)/b. Together with the approximation intervals this gives a closed P of the asserted size. For each rational dyadic interval I, approximate |P∩I| by subtracting the exact measure of finitely many rational intervals from |J∩I|. The two explicit tail bounds give a computable error, uniformly in J,η,I. This yields an algorithm for the measure, not just upper semicomputability.

For x∈P the dyadic cell containing x at each such scale was not accepted. It meets the required finite separation set since x∈D(n,∞). The infinite Euler product differs from R_Y by more than h with probability at most 1/[(Y−1)h], by the first moment of its tail. For h≥2^(−2K) this is less than c_j h. Hence μ([x−h,x+h])≤2c_j h, since otherwise the enlarged cell would have passed the prefix-mass test and its open cover would contain x. Monotonicity passes from dyadic to every smaller radius. With k comparable to K, this proves the stated rate.

## An alternative without numerical prefix constants

The same uniform construction of a positive computable-measure set works using only the qualitative block estimate. Form the rational finite unions U_j at threshold (j+1)²/2ʲ. Fix rational λ=η|J|/16. In the range 2ᵃ≤j+1<2^(a+1) retain U_j only if its exact length is at most b_j=λ·2^(−a−⌊a/2⌋). The budgets over this entire range sum to at most λ·2^(−⌊a/2⌋); their series is ≤4λ with an explicit computable tail. For fixed n the block theorem gives |U_j|≤C(n)/(j+1)². For every sufficiently large a this is ≤b_j, so all sufficiently late U_j are retained. Replacing the U_j exclusions by this clipped list therefore leaves the same quantitative rate on the resulting closed set. The first valid index under this alternative is uniform in the point for fixed inputs. The numerical argument above supplies a computable onset as well.

## Degree-preserving construction

Given any positive-mass closed rational cylinder in the construction, search for two closed dyadic subintervals strictly inside it, with disjoint closures and lengths at most half the parent's, both having positive P-mass. Positivity is semidecidable from the measure algorithm, and the search succeeds because a positive Lebesgue measure has no atoms. A computable enumeration starting at J therefore gives a binary tree of disjoint nested intervals. The unique limit selected by an input sequence lies in P by closedness; their lengths tend to zero effectively. Conversely the two child closures have a positive computable separation, so the input bits can be recovered from the resulting real. Taking a constant input gives a computable example. Strict containment at every stage also excludes dyadic ambiguities if the child intervals are dyadic: an eventual dyadic rational would be an endpoint at every sufficiently fine dyadic level.

The proof also upgrades the [effective block argument](quantitative-sparse-density.md) from Martin-Löf randomness to Schnorr randomness for the fair and the specified sparse-digit fillings. For fixed n and rational ε>0 the block sets are finite rational unions. Their fair (or pulled-back sparse) measures are computable, since the bit-insertion distribution is computable and atomless. The summation bounds in that argument have computable tails for each fixed n,ε. The same holds for the rational approximation intervals, by the explicit dyadic sums (with the sparse law an extra O(log(l+2)) factor on bin l). These are total Solovay tests. The rational exceptions form a separate uniformly computable null test for each specified rational. No running-time bound is asserted.