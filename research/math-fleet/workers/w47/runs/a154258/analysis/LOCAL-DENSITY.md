# Density in a fixed residue class

Let R be the set of n represented in the exact conjecture, and fix q≥1 and r modulo q. Call r supported when there are s₀,t₀≥2, at least one giving an odd Fibonacci number, for which r−F_{s₀}−F_{t₀}² is coprime to q. The following dichotomy strengthens the first-moment estimate from a count of triples to a count of distinct integers.

* In a supported class, for all sufficiently large X, at least c(q,r)X distinct integers in [X,2X] belong to the class and to R, with c(q,r)>0.
* In an unsupported class at most O_q((log X)²) integers through X belong to the class and to R. In fact the same bound holds for the number of representing triples through X.

Consequently, the presence of a coprime residual is equivalent to positive lower density of represented integers in the fixed class, relative to all integers in that class. This is a paper argument. The positive constant can depend on the class and the modulus.

## Lower bound

Fix the witnessing indices and write b=F_{t₀}². Let a be the reduced residue r−F_{s₀}−b mod q. Choose T a positive period of the Fibonacci pair modulo lcm(2,q). Restrict s≥2 to s≡s₀ mod T and F_s≤X/4, retaining the parity of F_s and the residue F_s mod q. For sufficiently large X there are ≫_T log X choices, by exponential growth of Fibonacci numbers. Keep t=t₀ fixed and take odd primes in [X,3X/2] congruent to a mod q. The prime number theorem for a fixed reduced arithmetic progression supplies ≫_q X/log X primes. For X≥4b, all the resulting n=p+F_s+b lie in [X,2X] and in the required class. There are ≫_{q,r} X pairs counted with multiplicity.

Write h_X(n) for this restricted multiplicity and u(m) for the number of pairs m=p+F_s with p prime and s≥2. Within s≥2 the Fibonacci values are distinct. Translation and restriction give h_X(n)≤u(n−b) pointwise. Lemma 3 of K. S. Enoch Lee gives the bound sum_{m≤Y} u(m)² ≪ Y. Hence the sum of h_X(n)² over the dyadic interval is O(X). Cauchy–Schwarz bounds the number of n with h_X(n)>0 below by (sum h_X)²/(sum h_X²) ≫_{q,r} X. Fixing t is essential in this comparison because it gives a single translation of Lee's multiplicity function.

## Upper bound

If a representation contributes to an unsupported class then its odd prime p is not coprime to q. Only prime divisors of the fixed q can occur. Every term is nonnegative, so n≤X forces F_s≤X and F_t≤sqrt(X). This gives O((log X)²) index pairs, and each pair has at most ω(q) possible prime residuals. For q=1 the only class is supported.

For example, every class modulo a prime power is supported by the Lean theorem in positive/Positive.lean. Each such class therefore has positive lower density of represented integers. Pointwise positivity is stronger and remains open.

K. S. Enoch Lee, [On the Sum of a Prime and a Fibonacci Number, Lemma 3](https://arxiv.org/pdf/1011.0173). [Zhi-Wei Sun's sequence and conjecture](https://oeis.org/A154258).
