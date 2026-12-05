# Growing clusters on one ordinary Fibonacci row

Let F be the Fibonacci sequence. Fix Q≥1 and an eligible seed (s,t₀) with s,t₀≥2 and gcd(a−F(s)−F(t₀)²,Q)=1. The row s is fixed throughout. Write log₂ X and log₃ X in this note for log log X and log log log X, respectively. For any fixed 0<ε<1, the following assertions hold for every sufficiently large X.

* There are at least X exp(−C(log X)^(1/5) log₂ X) integers n∈[X,2X], n≡a mod Q, for which at least c log₂ X different primes give original representations **in this one row**. Every squared index used is O((log X)^(1/5)), and every corresponding prime exceeds n−exp(C(log X)^(1/5)).
* There are at least X exp(−C(log₂ X)^5) such integers for which each of the c log₃ X largest primes at most n gives an original representation in this row. Each of these primes is at distance at most (log X)^ε below n. In addition every integer from n through n+c′ log X/(log₂ X log₃ X) is composite.

The positive constants can depend on the fixed class, seed and ε. Integer parts are understood. The second assertion is about the actual largest primes below n, even when higher primes at non-Fibonacci offsets are considered. The lower bounds are X^(1−o(1)) and permit zero density.

## An admissible tuple without a primorial loss

Choose the compatible even modulus q and parity lift of the supported progression as in [the fixed-multiplicity result](PREDECESSOR-PRIMES.md). Fix a state period T modulo q. Restrict the squared indices to tᵢ=t₀+iT, 1≤i≤k, and put hᵢ=F(s)+F(tᵢ)². All hᵢ have the seed residue modulo q and preserve parity. They are distinct and positive, and max hᵢ≤exp(C₀ k) with C₀ fixed. We may multiply T by any fixed prescribed index stride.

Choose b≡a mod q just above max hᵢ, so 0≤b−hᵢ≤exp(O(k)). Use the linear forms Lᵢ(z)=qz+b−hᵢ. For ℓ|q their common residue is a unit. At every other prime ℓ (necessarily odd), their forbidden residue set in z is an affine image of a subset of the squares modulo ℓ. It has at most (ℓ+1)/2<ℓ elements, independently of k. This proves admissibility without making the tᵢ share a period modulo the primes ≤k. This saving allows the number of indices to grow.

For the common sieve input take x comparable to X/q, all integer parameters, and all primes. For example x=ceil(X/q); the excess at the top endpoint n=2X+O(b+q) costs O(b+q) integers, negligible compared with either lower bound. The elementary distribution conditions of Maynard's Hypothesis 1 hold for the full interval. For its prime condition use his proof of Theorem 3.2, equations (6.15)–(6.17), with a fixed leading coefficient q as in the proof of his Theorem 3.3. Here are the transfer details. Outside the prime B selected by Landau–Page, the Bombieri–Vinogradov variant there bounds the summed error up to level 1/3 by O_q(x exp(−c√log x)). For fixed q, B is eventually coprime to q. Use moduli qr for r≤x^(1/4), discard all moduli divisible by B, and restrict to the reduced residue determined by the linear form. All intercepts are in one reduced class modulo q. Shifting both endpoints by an intercept of size exp(O(k)) costs at most O(x^(1/4) exp(O(k))) in the summed error. Replacing the expected fixed-q prime count by the actual count has the same exponential saving after the harmless sum of reciprocal reduced-class counts (the fixed-q prime number theorem has an exponential square-root-log error). Maynard's normalized factor is φ(qr)/φ(q). These estimates supply the required power (log x)^(−100k²) for k≤(log x)^(1/5). The mean prime input in Theorem 3.1 can be taken with δ≥1/2. All coefficients are nonnegative and within the theorem's size hypotheses.

For the first assertion choose k=floor((log x)^(1/5)), or a fixed smaller multiple. Maynard's Theorem 3.1 supplies at least c log k prime values among the Lᵢ at ≫x exp(−Ck)/(log x)^k parameters. Since log k is comparable to log₂ X, the claimed count and multiplicity follow. This uses the first (unrestricted multiplicity) conclusion of the published theorem. The k prime candidates all lie within exp(O(k)) of the target.

For the second assertion choose k=floor(c₀ log₂ x) for a sufficiently small positive constant c₀ that b≤(log x)^(ε/2). Use the consecutive-prime proof of Maynard's Theorem 3.1. His displayed (6.13) and the sentence following it impose the stronger property that **all** primes in [qz,qz+η log x] come from the specified forms, with η=c₁/(k log k). The positivity argument gives ≫x exp(−C k⁵)/(log x)^k such z with at least c log k prime values. The conditions on the intercepts hold since b=o((log x)/k²). Each exhibited prime is at most n=qz+b, and all lie in [n−max hᵢ,n]. There are no primes in [n,qz+η log x] since all hᵢ>0. Its length is at least (η/2) log x for X sufficiently large. This proves the second assertion with the claimed following run of composites.

## A growing number of targets sharing the same largest primes

Apply the second construction to the shifts hᵢ=F(tᵢ)² alone, letting q=2, taking the target y even, and choosing tᵢ=3i+2. Then F(tᵢ) is odd and the same square-image argument applies. For every s≥2 with

    F(s) ≤ c′ log X/(log₂ X log₃ X),

the m≥c log₃ X largest primes at most y+F(s) are precisely the same m largest primes at most y. For each of them p there is one t(p) independent of s giving y+F(s)=p+F(s)+F(t(p))². Thus there are ≫log₂ X **distinct simultaneous target integers** at each such y, including the three consecutive values y+1, y+2, y+3. This also specifies a block of ≫log X/(log₂ X log₃ X) consecutive composite integers containing all these targets. Endpoints can be kept inside [X,2X] by discarding another O(log X) bases. Multiplicity, ordinary-row count, and the following prime-free interval therefore all grow in the same construction.

This paper deduction invokes the analytic theorem. The project separately formalizes finite CRT isolation and explicit predecessor examples. The unbounded pointwise claim remains open.

James Maynard, *Dense clusters of primes in subsets*, Compositio Mathematica 152 (2016), especially Theorem 3.1, §6 equations (6.13)–(6.17), and the fixed-slope application preceding equation (6.18). https://doi.org/10.1112/S0010437X16007296
