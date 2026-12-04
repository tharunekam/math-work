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

## A positive proportion with many distinct prime summands

In every supported class there are constants c₁,c₂>0 such that, for every sufficiently large X, at least c₁X integers in [X,2X] have at least c₂ log X **distinct prime summands** in admissible representations. The following refinement uses the same published second-moment estimate.

Put L=log X/log φ. In the witnessing index classes modulo T, use only 3L/4≤s≤7L/8 and L/8≤t≤L/4. These windows contain ≫_T log X indices each. Between successive permitted s the Fibonacci gap is ≫ X^(3/4), whereas F_t²≤O(X^(1/2)). Hence the shifts F_s+F_t² attached to different s are distinct for all sufficiently large X. At a single s the squares strictly increase, giving distinct shifts throughout the rectangle. Every shift is o(X). Select primes p in [X,3X/2] in the same reduced residue a modulo q. All triples yield an admissible n in [X,2X] and in the chosen class. Their total multiplicity is at least cX log X for a fixed c>0. For a fixed n all these triples have different prime summands, as n minus a distinct shift is distinct.

Let H(n) count these triples and let H_t(n) count the contribution at t. Pointwise H_t(n)≤u(n−F_t²). Summed over n∈[X,2X], the square of each translated count is O(X), uniformly in t by Lee's Lemma 3 at 2X. Finite Cauchy–Schwarz over the O(log X) indices t gives
```math
\sum_{X\le n\le 2X} H(n)^2
\le (\#\{t\})\sum_t\sum_{X\le n\le2X} H_t(n)^2
\ll X(\log X)^2 .
```
There are at most 2X integers in the interval for X≥2. Those with H(n)<(c/4)log X carry at most (c/2)X log X of the first moment. The remaining integers carry at least (c/2)X log X. Applying Cauchy–Schwarz on that set gives a cardinality lower bound ≫_{q,r} X. This holds on each sufficiently large dyadic interval. Sun's stronger conjecture would require a positive logarithmic lower bound eventually at every integer. See Remark 3.2 of [Sun, Mixed Sums of Primes and Other Terms](https://arxiv.org/pdf/0901.3075).

## Sharp count for a nonempty unsupported class

If an unsupported class contains even one represented integer, fix one of its triples (p₀,s₀,t₀). Keep p₀ fixed and vary s,t along the witnessing residue classes modulo the same Fibonacci period T. All such triples preserve parity and the class modulo q. Choose the two separated index windows used above. They produce ≫_{q,r}(log X)² distinct shifts, and p₀+F_s+F_t²≤X for sufficiently large X. Combining this lower bound with the exceptional-prime upper bound gives Θ_{q,r}((log X)²) distinct represented integers **through X** in that class. For cumulative counts, every fixed residue class therefore has one of three growth rates: identically zero, order (log X)², or order X. A lower bound in each dyadic interval is established for the supported case only.
