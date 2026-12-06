# Inverting the order and the complementary factor

For a witness N=k⁴+1, write d for the multiplicative order of 3 modulo N. Then N divides 3^d−1 and d divides k⁴. Every odd prime divisor of N is 1 modulo 8 because k modulo that prime has order 8. The 2-part of N divides 2. Thus a certified factorization of 3^d−1 gives a finite and exact set of candidate divisors, whatever the size of k. For a prime q|N, write t=N/q. Fermat's theorem and k⁴=(q−1)t+(t−1) give q|3^(t−1)−1. Inverting this latter identity enumerates the possible prime q for each t.

The companion pair of programs certifies every cofactor 2 through 350 impossible, including every candidate prime of the corresponding exponential integer when the fourth-power residue obstruction does not already apply. It excludes every order 1 through 136 and 192 of the first 200 orders. The eight incomplete order factorizations are 137, 151, 161, 163, 173, 181, 191, 199. The actual hits for completed orders are the primes 2, 17 and 1297. Check the receipt for each individual exponent. These quantifiers leave the unrestricted existence statement open.

The Cunningham Project's prime-factor proposals are used solely as trial divisors. The source is the publicly readable November 29, 2026 main table at https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt, in the base-three sections. For an odd index d use the minus table; the plus table at m relates to d=2m. All products, fourth powers, divisibilities and modular comparisons are independently verified. Composite or missing hint values do not imply a complete decomposition.

The prime certificates use elementary trial division, the n−1 criterion, and a complementary n+1 criterion. For the latter fix D coprime to the odd candidate n. The supplied points a+b√D have norm one modulo n. For each prime-power factor q^e of n+1 included in F, the supplied point raised to n+1 is one. Raising it to (n+1)/q yields c+d√D with gcd(c−1,d,n)=1. At every prime p|n that order therefore contains the full q-primary part. All points use the same D. In the quadratic algebra over F_p the norm-one group has order p−1 in the split case and p+1 in the field case. Hence F divides that single group's order at each prime divisor. If (F−1)²>n, then every prime divisor exceeds √n, proving primality. Every q used is recursively certified. The independent verifier implements its own quadratic powering and checks norm, orders, the gcd condition, strict numerical threshold and recursion.

    node inverse-norm-search.js 200 350 cunningham-factor-hints.json > inverse-200-350.json
    node verify-norm-search.js inverse-200-350.json

The original question is https://math.stackexchange.com/questions/3336724/are-there-any-3-fermat-pseudoprimes-of-the-form-k41 .
