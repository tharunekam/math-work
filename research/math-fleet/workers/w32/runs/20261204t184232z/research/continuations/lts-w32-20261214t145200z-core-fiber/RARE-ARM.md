# Rare opposite-arm witnesses obstruct almost-universal divisor cover

Classification: RESEARCH_ONLY. This complements the edge-averaged mass inequality and the label-sensitive ternary fiber bound, which may miss a rare but catastrophic pin. It is a negative construction, not a root candidate.

For a selected p, let A_i,B_i be the sets of points having tag i∈{1,2,3}; 3 denotes core. Suppose there is at least one nondividing mixed edge at p, i.e. strictly opposite arm tags. Let m₀=min(|A₁|+|A₂|,|B₁|+|B₂|). At least one accessible opposite-arm target set has size ≥m₀/2. To see this, choose a larger arm on each side. If these arms are opposite, they are accessible to each other. If they agree, existence of an opposite pair forces a nonempty other arm on at least one side; it accesses the larger arm on the other side.

Assume all pins have at most t core primes (or the witnessing pin has that property), and D is an upper bound for every actual squared mixed label. If P p²>3D, each accessible edge has Q(L)≥p and the triangle capacity M(L)≤2. The weighted pinned sum in CORE-FIBER.md gives
  K ≥ m₀ / 2^{t+2}.
If P p>4D the stronger pair cap one gives K≥m₀/2^{t+1}. No positive fraction of nondividing edges is assumed. In particular, at m=floor(N/H) if each color has a fixed positive noncore proportion at such a prime and t≤(log₂ log N)/2+O(1), with constants independent of H, then K ≫ N/(H√log N). Thus merely making almost all mixed edges divisible cannot evade the accuracy-dependent criterion in this regime.

## Explicit balanced family with almost universal selected prime divisibility but K≥n

Take n=k², k≥2, and choose any finite collection of distinct split primes all >12n, at least two. Let P be their product and α∈Z[ω] the product of one of the two conjugate norm-p generators at each prime. Put β=conj(α); α,β have norm P and opposite noncore arms at every selected prime. Let
  U_B={1,…,k}×{1,…,k},
  U_A={k+1,…,2k}×{1,…,k} excluding (2k,k).
Embed these as Eisenstein integer points. Set B=α U_B, A=α U_A ∪ {β}. All quotient norms are positive and ≤5n<min p, so every majority point is noncore of the same tag as α at every selected prime. β is strictly opposite, hence the colors are disjoint and have n each. The squared occupied radius is at most 5nP, so R/P≤sqrt(5n/P); the full rational CRT period is P. One may choose increasingly many widely separated split-prime blocks above 12n with divergent sum(log p/p), using the usual divergence of the reciprocal primes in the progression 1 mod 3. This is conditional only on these standard prime blocks, not on any asymptotic palette estimate.

Every majority mixed edge has label P N(u−v) and hence is divisible by P. One such label is exactly P, obtained from the adjacent quotient points across the boundary between the two boxes. All outlier edges have labels coprime to P. If two distinct b,c∈B gave equal distance from β, the unique nondividing residue at each selected p would force b≡c mod P in both integer coordinates. This would give N(b−c)≥P². But N(b−c)=P N(u−v)≤7nP<P². Hence the outlier pin has n distinct labels. The majority and outlier palettes are disjoint, and the complete exact count is
  K=K_major+n.
The spectrum is primitive (it contains P and a label coprime to P). At every selected prime exactly n(n−1) of the n² mixed edges divide p and n do not. Thus the dividing-edge fraction tends to one, and all selected primes are active; average log divisor mass can be arbitrarily large, yet the full balanced palette is at least n. The quotient majority palette is an ordinary compact Eisenstein lattice palette (standard O(n/√log n) upper estimate), which does not control the complete mixed palette after adjoining β.

rare-arm.js executes six exact finite instances with n=4,9,16,36,64,100 and three widely separated blocks of two split primes. Every coordinate, product, label and norm is computed using BigInt. All 15,745 mixed edges were replayed in the alternate norm identity and every mandatory/nondividing condition verified. Counts are in rare-arm.json; all exact coordinates and complete sorted palettes are retained. This is an explicit obstruction witness, not an improved balanced upper bound. Worker-selected primes and sizes; no external reviewer.
