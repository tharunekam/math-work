# Independent review of the fixed-defect odd-part sieve

Reviewed source 43c98db4407ff8600ddab1876b6d32bbf7840cac in tharunekam/math-work.

**Verdict.** The one-exponent estimate, the counting theorem (1) for both signs, the positive fixed-defect convergence result and the growing-defect large-block bound pass. For general negative k the asserted absolute-weight convergence is a tail assertion: a finite solution can have logarithm zero. The example and precise endpoint qualification appear below. The main centre 3/4 has no such singularity.

## From the equation to local tests

For any m, including nonsquarefree m, p|m implies p−1|φ(m). If p is odd and p∤ab, then p|b2^t z−k implies p|m in a genuine solution. The odd part h(p) of p−1 then divides z. The coefficient b2^t is invertible modulo p and gcd(p,h(p))=1, giving one class modulo p h(p) with the two divisibilities, also when p|k or h(p)=1. The tests are necessary; the proof never treats a passing residue as sufficient. For fixed t,z,k the affine equation recovers at most one m. Positivity of f away from actual solutions is unnecessary for using its congruences.

## The adaptive CRT count

For Y=c log V, log lcm(1,…,floor Y)=ψ(floor Y) gives M≤V^(1/4) on taking an absolute c sufficiently small. At the p step all prime powers in h(p) divide M and have base strictly below p. Thus h(p)|z is determined by the past, even if h(p) contains a repeated prime. When testing p is necessary, exactly p^(e−1) out of p^e lifts are excluded; the identity of the forbidden residue can depend on t,k. At an untested prime, or when h(p)|z, all p^e lifts are allowed. Every admissible leaf has probability ∏ 1/a_p under uniform choices among the a_p allowed lifts. Multiplication by ∏(a_p/p^e) gives exactly 1/M leaf by leaf. This proves the change of measure with its stated direction.

Extract ∏_{odd p≤Y,p∤ab}(1−1/p)≪_(a,b)1/log Y from that product. Its remaining factor has log at most 2∑_{p≤Y,h(p)|z}1/p. Grouping p=1+2^i h by odd h and summing all i≥1 gives an upper bound 2∑_{h≤Y,h|z,h odd}1/h≤2T. The last product over odd prime divisors permits all their powers and hence majorizes every relevant divisor. All divisibility tests in this expression are invariant modulo M.

At each odd coordinate the conditional chance of p|z is at most 1/(p−1) even after previous constraints, since at most one residue class mod p is deleted. This is a statement about the adaptive law, not about the uniform law conditioned on final survival. For p>y≥3 the conditional factor for exp(y B_p/p) is at most 1+(exp(y/p)−1)/(p−1). Successive conditioning backward through the last tested coordinates yields an absolute product bound exp(O(y∑_{n>y}n^(−2)))=O(1). Let y=exp(w/(4C₀)). The deterministic product through y is ≤C₀ log(3y)≤w/2 for w large. The event T>w therefore forces ∑_{p>y}B_p/p≥log(2)/2, because −log(1−1/p)≤2/p. Its probability is O(exp(−y log(2)/2)); it is zero if y≥Y. Integrating 2 exp(2w) times this tail gives E exp(2T)=O(1), uniformly in Y,t,k. This supplies the claimed number of small-prime classes without any independence assumption on the indicators.

## The medium sieve, including its denominator and rounding

For each surviving r mod M, the relevant w form consecutive integers in an interval of real length V/M. For sufficiently large V, every prime Y²<p≤D=floor(V^(1/20)) is prime to b2^t M, so one residue in w is forbidden, regardless of the size of the coefficients or of k. It is legitimate to sieve out all such divisors in this branch because solutions possessing one are counted in a separate upper bound.

The allowed indices are squarefree, supported above U=Y² and at most D. They form a divisor-closed set. The squarefree sum through D of 1/φ(n) is ≫log D by 1/φ(n)≥1/n on its support and positive squarefree density. In each such n take the product v of its primes >U. The complementary factor is supported ≤U, and φ is multiplicative between the two. Removing their joint size restriction therefore gives an upper bound G∏_{p≤U}(1+1/(p−1))≪G log U. Hence G≫log D/log U; no auxiliary truncation estimate or AP density conjecture is required.

With the stated Möbius weights, ∑_{d:r|d} λ_d/d=y_r follows since every intermediate divisor between r and an allowed multiple is allowed. Also λ₁=1 and |λ_d|≤d because the corresponding absolute subsum of 1/φ is at most G. A no-hit integer has only d=1 in its weighted sum; the square is nonnegative everywhere. CRT at [d,e] counts V/(M[d,e])+O(1) uniformly, including interval endpoints. Expanding gcd(d,e)=∑_{r|gcd(d,e)}φ(r) gives the main form ∑ φ(r)y_r²=1/G. The error per class is ≤O((∑_{d≤D}d)^2)=O(D⁴). Thus summing over O(M/log Y) classes costs O(V log U/(log D log Y)+M D⁴)=O(V/log V), using log U=2 log Y and M D⁴≤V^(9/20).

In the complementary branch every genuine solution with some U<p≤D dividing f(z) lies in the single class modulo p h(p). Summing over p gives O(V∑_{p>U}1/(ph(p))+D). For h≤U the sum over all i with 1+2^i h>U is O(1/(Uh)) after including the factor 1/h; for h>U it is O(1/h²). This proves O(V log(2U)/U+D)=O(V/log V). Ignoring all small-prime tests in this branch overcounts safely. The resulting bound for each fixed t is independent of t,k. A bounded V can be covered trivially.

## Dyadic summation and the signed qualification

For |k|≤X^κ with κ<1, φ(m)=(am+k)/b is between fixed positive multiples of X for all sufficiently large X. In V≤z<2V this places 2^t in a fixed-ratio interval, giving O_(a,b)(1) candidate exponents, independently of k,V. Summing V/log(2V) over dyadic V≤Z, including V=1 for odd part one, gives O(Z/log(2Z)); enlargement of the last band is harmless. This verifies (1) for both signs and without squarefreeness.

For fixed k>0 the denominator log(2bφ(m)/k) is nonzero for every positive solution and ≍log m on the tail. The cutoff at X=2^j is O(j/(log log j)^(1+ε)), so the convergent block majorant is O(1/(j log j (log log j)^(1+ε))). For growing signed defects in the specified range, 2bφ(m)/|k|≫X^(1−κ), uniformly for large X. Summing 1/|k| costs O(log(2K)), as claimed.

For a general fixed negative k the same bound proves **tail** summability. An unqualified sum over all initial solutions can be undefined. Example: a=4, b=5, m=30 gives φ(m)=8, k=−80, z=1 and 2bφ(m)/|k|=1. This squarefree m also satisfies the odd-part cutoff (2). For fixed parameters a logarithmic pole can occur only at am=3|k|/2, hence at most once. One may restrict to sufficiently large m, or explicitly omit that point in defining the full negative series. At the paper's principal centre x=3/4 a pole would force φ(m)/m=x/3=1/4; the reduced denominator of φ(m)/m divides the squarefree rad(m), ruling this out. The qualification leaves every large-block counting and weight estimate intact.

The argument establishes convergence on the stated odd-part sector. It gives no estimate for the complementary unrestricted defect-one series or the full Erdős 50 assertion.

Classical prime inputs used: J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois J. Math. 6 (1962), 64–94. https://doi.org/10.1215/ijm/1255631807
