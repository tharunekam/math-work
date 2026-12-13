# Uneven multi-prime blocks: support-weighted height threshold
Research-only ordinary extension of COUPLED-PAIRS.md. No root acceptance.

The previous theorem extends to arbitrary disjoint nonempty prime blocks Q_j and arbitrary phases, provided only log P=O(b log b), P=product Q_j. No individual block-height bound is needed. Define y_j=exp(-log(2)*log Q_j/log b) for b>=2 and local weighted masses
  W_r(line)=1+4(y_(2r-1)+y_(2r))+10 y_(2r-1)y_(2r),
  W_r(triangle)=1+6(y_(2r-1)+y_(2r))+18 y_(2r-1)y_(2r).
Then the number K of actual mixed distances in either complete balanced family satisfies
  K >= exp(-o(b)) product_r W_r.
The o(b) is uniform in phases and blocks along sequences satisfying a fixed O(b log b) height bound.

Proof. Weight every pattern by product of y_j over active coordinates. The same-bit local mass for line is 1+6xy and opposite mass is 4(x+y)+4xy; for triangle they are 1+12xy and 6(x+y)+6xy. Since log P<=C b log b, at least b/2 pairs have combined log Q<=2C log b. Call these moderate. Both weights on a moderate pair are at least 2^{-2C}. All weights are <=1. Consequently for moderate pairs the magnitude of the signed parity difference divided by W_r is bounded by rho<1 depending only on C (both parity masses bounded below). The total weighted odd mass is (product W_r - product signed differences)/2 = (1/2+o(1)) product W_r.

For each j choose one representative prime p_j in Q_j. These primes are distinct and >16. Use the private component at p_j to identify absence of coordinate j. As before, if j is active but p_j divides the attained norm, the complementary component vanishes. Sample independent local differences proportional to their local weights, prior to imposing global odd parity. In each moderate pair other than the pair of j, the two patterns +/-(1,0) together have probability 2*y_first/W_r bounded uniformly below by a positive constant. (Each has weight y_first; the earlier one-prime proof used y_first=1/2.) Conditioning on their selection and the remaining differences yields independent fair signed nonzero residues at p_j. There are at least c b selected pairs except on probability O(1/b), by Chebyshev for a sum of independent Bernoulli variables whose mean is >=c' b and variance <=b. The finite-field Fourier/Holder estimate from COUPLED-PAIRS.md gives probability O(b^{-1/2}+1/p_j) of extra divisibility. Expected number of extra representatives is O(sqrt(b)+log b). Discard patterns with more than ceil(b^{3/4}) extras; their total weighted mass is o(product W_r). Odd good patterns retain (1/2+o(1)) product W_r.

For a fixed actual label L its set Z of divisible representative primes determines each good support up to exp(o(b)) choices (the complement is contained in Z and at most ceil(b^{3/4}) active slots lie in Z). Given support S divide the Gaussian vector by product of gamma_j for omitted slots, not just their representative primes. This is an integral injective map to Gaussian vectors of norm M=L/product_{j notin S}Q_j, with M<=64 b^2 product_{j in S}Q_j. The elementary small/large prime factor split at b/(log b)^3 now gives
  log tau(M) <= log(2) sum_{j in S} log Q_j/log b + o(b)
uniformly, because log M=O(b log b). Indeed small factors contribute O(b/(log b)^2); large factors contribute at most log(2)*log M/log(b/(log b)^3), whose denominator replacement costs O(b log log b/log b). Hence total pattern weight per support and label is bounded by 4 tau(M) product_{j in S} y_j <= exp(o(b)). Summing supports yields exp(o(b)); divide the good odd mass by this bound. This counts actual attained labels and uses no random prime-root assumption or independence of parity-conditioned differences.

## Explicit average-height obstruction
Put c_b=log P/(2b log b), and write A=8,B=10 for line, A=12,B=18 for triangle. AM-GM gives W_r>=1+A sqrt(xy)+B xy. The function t -> log(1+A exp(t)+B exp(2t)) is convex (its second derivative is the variance of {0,1,2} with the corresponding normalized positive weights). Jensen therefore yields
  K/n >= exp(-o(b)) ((1+A 2^{-c_b}+B 2^{-2c_b})/6)^b.
Thus no root-scale improvement in these complete families whenever c_b remains below the respective threshold by any fixed positive margin:
  line c_*=-log_2((sqrt(264)-8)/20)=1.2778703271862235...;
  triangle c_*=-log_2((sqrt(504)-12)/36)=1.7845016511909249....
This covers uneven, widely separated blocks under the stated aggregate height constraint. It is stronger than the crude vector-divisor threshold and the previous unpadded theorem. It does not cover very high block products, sparse correlated submasks, or the exact threshold.

## Review
The representative prime is used only for support ambiguity, while the entire omitted Gaussian block is used for the representation bound. The good-pattern probability is unconditional, with odd parity imposed afterward. Moderate blocks need not be consecutive or equal-sized. The convexity argument uses pairwise geometric means so no assumption on the balance of odd/even slot heights is needed. Positive full root is not obtained. No independent external reviewer or Lean proof of this full analytic theorem.
