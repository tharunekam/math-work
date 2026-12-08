# Many distinct rough residuals between the adjacent squares for every supplied input

Let m be a sufficiently large prime and n=m²+u an original eligible input, with u=F_i+F_j²≤2m, i,j≥2 and at least one of F_i,F_j odd. Write log_k for the k-fold iterated natural logarithm. Uniformly for every such supplied pair, there are at least (log m)^(2−o(1)) distinct positive odd residuals r=n−F_s−F_t², each different from m², with

    (m−1)² < r < (m+1)²

and with every prime divisor exceeding

    Y(m) = log_2(m) · sqrt(log_3(m)/log_4(m)).

Both competing indices are at least two and the required parity eligibility holds. More generally, for every ε>0 one can take Y=c_ε log_2(m) log_3(m)/log_4(m), with c_ε>0 sufficiently small, and retain at least (log m)^(2−ε) distinct residuals. The total number of possible residuals in this same adjacent-square band is O((log m)²), because its shifts have F_s+F_t²≤4m. This is a uniform constructive supply of candidates on the original input domain. Their missing prime factors need only exceed Y; the registered H2 condition would require excluding all proper prime factors below m.

## A common Fibonacci period and its size

Let P(y) be a common multiple of the Fibonacci periods modulo every prime q≤y. For q≠2,5 the two characteristic roots are distinct. In the split case each lies in the unit group of the prime field, so the period divides q−1. In the nonsplit case Frobenius exchanges the two roots, whose product is −1, so both have (q+1)-st power −1 and the period divides 2(q+1). The exceptional periods for q=2 and 5 divide 3 and 20, respectively, by direct recurrence. It suffices to use 120 times the least common multiple of all q−1 and q+1 for odd primes q≤y. In particular P(y) is divisible by the parity period 3. This choice satisfies

    log P(y) ≪ y log log y / log y.

Here is a proof of the bound. Prime powers of exponent at least two in that least common multiple contribute O(√y log² y) to its logarithm even if all prime powers up to y+1 are counted. The first powers of primes ℓ≤y/log y contribute O(y/log y) by Chebyshev. For each remaining ℓ dividing some q±1 there is an integer k≤2 log y and a sign with q=kℓ±1 prime. At fixed k the number of such prime ℓ is

    ≪ [k/φ(k)] · (y/k)/(log(y/k))².

This is the upper-bound sieve for the two linear forms x and kx±1. For the plus sign it is explicit in Luca and Pomerance, *On the range of Carmichael's universal-exponent function*, Lemma 3.1. The minus sign has the same standard proof: the forbidden residues for every sieve prime are the images under x↦−x of the plus-sign residues, and counts in an interval in each congruence class have the same length main term and O(1) remainder. For sieve primes dividing k there is one forbidden class; for the remaining primes there are two, with the familiar parity exclusion when k is odd. The constants are uniform in k in this range. The sum of 1/φ(k) for k≤T is O(log T), for example by expanding k/φ(k)=Σ_(d|k) μ²(d)/φ(d) and noting that Σ_d μ²(d)/(d φ(d)) converges by an Euler product. Summing the bound over k and weighting each ℓ by log(y+1) proves the estimate. Source: https://www.math.dartmouth.edu/~carlp/rangeoflambda12.pdf.

The weaker log P(y)=o(y) also has an elementary fixed-progression proof. Split ℓ at y/T for fixed T. For every fixed k≤2T, primes ℓ with kℓ±1 prime have relative density zero among the primes. To see this, remove the one forbidden reduced class for ℓ at each of finitely many odd primes s not dividing k, apply the prime number theorem in the resulting fixed progressions, and let the finite set grow. The product of 1−1/(s−1) tends to zero. The rare case kℓ±1=s contributes finitely many exceptions. Taking y to infinity before T gives log P(y)=o(y). This already allows every fixed multiple of log_2(m) while retaining (log m)^(2−o(1)) candidates.

## Construction and collision control inside the original square band

Put H=log(m)/log(α) with α=(1+√5)/2. Choose all indices s and t satisfying

    H/6 ≤ s ≤ H/3,             s ≡ i mod P(y),
    H/3 ≤ t ≤ 5H/12,           t ≡ j mod P(y).

The intervals have length comparable to H. When P(y)=o(H), they supply at least a constant times (H/P(y))² pairs uniformly over every initial i,j. Binet's elementary growth bounds give F_s=O(m^(1/3)) and F_t²=O(m^(5/6)). Thus 2≤u′=F_s+F_t²≤2m for sufficiently large m. For successive possible t, even a unit increase in t changes F_t² by a quantity of order at least m^(2/3), exceeding the whole range of F_s. The intervals of possible sums for distinct t are disjoint. At fixed t the admissible s yield distinct F_s. Hence all the u′ are distinct. Discard the single possible equality u′=u.

For each test prime q≤y both competing Fibonacci values have the respective given residues modulo q, so the new residual is m² modulo q. Since m is prime and m>y, every such residue is nonzero. Taking q=2 gives an odd residual and separately preserves the required Fibonacci parity. Both u and u′ are between 2 and 2m, so their difference is between −2m+2 and 2m−2, which proves the strict adjacent-square bounds. For the first displayed Y(m), the period estimate gives log P(Y)=o(log_2 m); for the second choice log P(Y)≤C c_ε log_2 m for an absolute C and all sufficiently large m. These substitutions give the two stated counts, absorbing fixed interval constants by choosing c_ε smaller if necessary.

The recipe uses the supplied congruence classes modulo a period that grows with m. The fixed finite polynomial choices excluded in POLYNOMIAL-INDEX-SELECTORS-WITH-FIBONACCI-INPUT.md do not include this growing family of alternatives. What remains is to raise the roughness threshold from these explicitly controlled primes to all primes below m, or to prove primality for one of the many resulting residuals.
