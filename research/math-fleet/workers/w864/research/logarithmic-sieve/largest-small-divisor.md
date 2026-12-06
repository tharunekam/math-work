# A logarithmic upper bound for all passing inputs

Let S(X) count positive k≤X for which 3^(k⁴)≡1 modulo k⁴+1, including prime values of k⁴+1. Then S(X)≪X/log X. More generally, fix integers e≥1 and b≥2. If e=2ᵃv with v odd, and h is the number of positive divisors of v, then

    #{k≤X : b^(kᵉ) ≡ 1 modulo kᵉ+1} ≪_(b,e) X/(log X)ʰ.             (1)

This also gives Oᵣ(U/(log U)^τ(oddpart(r))) for passing inputs k=uʳ with u≤U in the registered quartic question. For every fixed 0<λ<η<1, the number of passing k≤X with a prime factor of kᵉ+1 between X^λ and X^η is

    ≪_(b,e,λ,η) X^(1−λ/(2e+1)) + X^η.                               (2)

Both estimates include all passing cases that meet their respective hypotheses. They give necessary distribution restrictions, with no conclusion that the quartic composite set is empty.

## Orders at one prime

For p∤b put d_p=ord_p(b). Define R_p by replacing each exponent w in the prime factorization of d_p by ⌈w/e⌉. Then d_p|kᵉ exactly when R_p|k, and d_p^(1/e)≤R_p≤d_p≤p−1. For passing k, each prime factor p of kᵉ+1 must satisfy p∤b and R_p|k. If ρ(p) is the number of roots of Xᵉ+1 modulo p, the two conditions together restrict k to precisely ρ(p) classes modulo pR_p by the Chinese remainder theorem. Each prime divisor of R_p is strictly smaller than p.

For a dyadic range P<p≤2P let D=P^(e/(2e+1)). Every prime of order ≤D divides the product of bʲ−1 over j≤D. Its logarithm is O_b(D²), so there are O_b(D²/log P) such primes (use P large; the possible factor b−1=1 causes no problem). All other primes have R_p>D^(1/e). The elementary prime-counting upper bound therefore gives

    Σ_(P<p≤2P,p∤b) 1/(pR_p) ≪_(b,e) P^(−1/(2e+1))/log P.            (3)

In particular Σ (log(2p))ʰ/(p R_p) converges. Counting the residue classes above gives at most e(X/(pR_p)+1) per prime. Sum (3) and the unit error for X^λ≤p≤X^η to obtain (2).

## Sieve after designating the largest small prime factor

Let z=X^(1/(20(e+1))) and Q=z^(3(e+1)). The particular constants are chosen only to make Q² negligible compared to X/z². Among the prime factors of kᵉ+1 at most z, designate the largest p. If there is no such prime use an unrestricted initial progression and set p=1 in the sieve below. Otherwise passing inputs with this designated p lie in the ≤e progressions modulo pR_p described above. Their lengths are at most X/(pR_p)+1, and X/(pR_p)≥X/z².

In one of these progressions write k=k₀+pR_p t. For each prime p<q≤z the variable t avoids exactly ρ(q) residue classes: multiplication by pR_p is invertible at q, and kᵉ+1 has no factor q in this range. Here for the empty case the multiplier is 1. The large sieve for sifted sets bounds the count by a constant times (N+Q²)/G(Q), for progression length N, where G(Q)=Σ_{d≤Q}g(d). The nonnegative g is supported on squarefree products of the sieving primes and g(q)=ρ(q)/(q−ρ(q)). Since 0 is never a root, ρ(q)<q even at the finitely many small primes.

To check truncation, give each squarefree product d of the sieving primes probability g(d)/∏(1+g(q)). A prime q is then included with probability ρ(q)/q. The mean of log d is ≤e Σ_{q≤z} log q/q ≤(e+1)log z for sufficiently large X. By Markov's inequality at least two thirds of the weight lies at d≤Q. Thus G(Q)≳∏_{p<q≤z}(1−ρ(q)/q)^(−1), uniformly in p.

For q∤2e, Xᵉ+1 factors into the distinct cyclotomic polynomials Φ_(2^(a+1)w) for w|v. Each has φ(2^(a+1)w) roots modulo q if q≡1 modulo 2^(a+1)w, and none otherwise. Mertens' theorem in these finitely many fixed reduced progressions gives Σ_{q≤z}ρ(q)/q=h log log z+O_e(1). Since Σρ(q)²/q² converges, the product above is bounded below by a positive constant times (log(2z)/log(2p))ʰ, uniformly for 1≤p≤z.

The large sieve consequently bounds each designated-prime class by

    O_e( X/(pR_p) · (log(2p)/log X)ʰ ).

Here Q²≤X/z² and any rounding of progression endpoints is absorbed. With p=1 use pR_p=1. Sum over the at most e classes per prime and then over p by (3). This proves (1). In particular the proof uses no distribution result for multiplicative orders, no unproved prime-value asymptotic and no assumption on the compositeness of kᵉ+1.

For the large sieve in this exact form see Kevin Ford, *Sieve Methods*, Theorem 6.5, https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf. An application displaying the same numerator and squarefree weights appears in Roman Holowinsky, *Sieving for mass equidistribution*, https://doi.org/10.4007/annals.2010.172.1499. Mertens' formula for each fixed progression follows by partial summation from the prime number theorem in arithmetic progressions.
