# Fixed-divisor sieves on the prime-square exceptional shells

Let S be the distinct eligible shifts F_s+F_t², s,t≥2 and at least one Fibonacci number odd. For a finite set of primes containing 2 let M be their product. Put L equal to the period of the Fibonacci pair modulo M. The map (u,v)↦(v,u+v) is invertible modulo M, so the orbit starting at (0,1) returns in 1≤L≤M² steps. Since 2 divides M, 3 divides L by the mod-2 period.

For a residue a mod M define w(a) as the number of index pairs (i,j) modulo L for which i,j are not both multiples of 3 and gcd(a−F_i−F_j²,M)=1. Write W_M(n) for the number of *distinct* eligible odd residuals n−h≥3 coprime to M. Uniformly over integers n tending to infinity,

    W_M(n) = w(n mod M)/(2L²) · (log_φ n)² + O_M(log n).

In particular, w(a)=0 implies W_M(n)=0 throughout that residue class. If w(a)>0 the full logarithm-squared order holds throughout the class. Excluding residuals equal to the sieve primes instead of counting them can change at most the number of those primes.

To prove the formula, in the outer rectangle F_s≤n, F_t²≤n there are (log_φ n)/L+O(1) ordinary indices and (log_φ n)/(2L)+O(1) square indices in each of the specified classes. Restricting each summand to at most (n−3)/2 gives an inner rectangle whose total discrepancy is O(log n). Thus the count with multiplicities has the asserted leading term for each class a. The eligible collision classification at ../shift-collisions/EXACT.md bounds the number of superfluous representations over *all* shifts of size ≤n by O(log n). This also bounds the loss in every residue class. A residual identifies the distinct shift uniquely. The same bound is uniform in a because M is fixed.

The exact finite calculation through the primes 2,3,5,7,11,13,17,19 gives M=9,699,690 and L=5,040. Among the 22,579,200 eligible period pairs the smallest surviving counts are 2,457,024 on even inputs and 2,607,136 on odd inputs. Both minima occur, respectively at a=2,890,460 or 4,830,398 and a=4,527,095 or 6,467,033 modulo M. Thus every input class has a positive leading coefficient. The direct evaluator first builds the eligible sum histogram. For each prime q dividing M it replaces each entry in every fiber modulo M/q by the fiber sum minus that entry. The combined convolution counts each unit residue exactly once by the Chinese remainder theorem. The independent extremum checks use Möbius inclusion–exclusion over divisors of M. These statements concern a fixed sieve.

## Unconditional improvement at every exceptional input

Fix d≥2 and k≥1, let M be the product of all primes ≤d, and let L be its Fibonacci pair period. If p is an odd prime exceeding d with p≥2^(kL+1)+2, every input n=p²+h with an eligible 2≤h≤2p has at least k+1 distinct odd residuals ≥3 whose prime divisors all exceed d. Exactly one of the constructed residuals equals p². No assumption on how h was represented enters the threshold.

Choose any h=F_s+F_t². Put h_j=F_(s+jL)+F_t² and r_j=p²+h−h_j for 0≤j≤k. The h_j are strictly increasing; their ordinary index changes by an entire period, so they all have the original residue modulo M and remain eligible. The recurrence gives F_(s+1)≤2F_s for s≥2, whence h_j≤2^(jL)h≤2^(kL+1)p. With the stipulated bound on p every r_j≥2p, and r_0=p². As r_j≡p² mod M, no prime ≤d divides any r_j and every r_j is odd.

This conclusion is uniform for a growing sieve. The elementary bound on the primorial is M≤4^d. To see this by induction, an even integer ≥4 is composite. At an odd integer 2b+1 the new primes above b+1 all divide the binomial coefficient (2b+1 choose b). This coefficient is at most 2^(2b), because the two equal central terms occur in the binomial sum. Multiplication by the inductive 4^(b+1) gives 4^(2b+1). Therefore L≤16^d, and the explicit sufficient condition is p≥2^(k·16^d+1)+2 and p>d. For any fixed k this allows d to grow on the order of log log p, uniformly in the eligible h. For fixed d the asymptotic formula strengthens the k+1 conclusion to order (log p)²: the particular pair for h witnesses w(n mod M)≥1 whenever p>d.

The exact registered sieve reduction requires the absence of every proper divisor below floor(sqrt n). The fixed-sieve asymptotic and growing cutoff above leave the existence of a prime residual at every exceptional input open.
