# Denominators of prime patterns at a finite positive tangent

Let X=∏ₚ(1−1/p)^{Bₚ}, with independent Bernoulli bits of means 1/p. Fix x∈(0,1) and an interval I of bounded real endpoints and positive length. Suppose the CDF of X has ordinary derivative L∈(0,∞) at x. At scale H→∞ take the marked squarefree product m through H. Throughout the conclusion, probability is conditional on X∈x+I/H.

Write c/d=φ(m)/m in lowest terms and g=m/d. Put c₀=c, d₀=d, Jᵢ=gcd(cᵢ,φ(dᵢ)), cᵢ₊₁=cᵢ/Jᵢ, dᵢ₊₁=φ(dᵢ)/Jᵢ, and Wₛ=∏_{i<s}Jᵢ^(s−i). For every such x and I, at all scales in conditional probability,

    d/√(H log H) → ∞,
    J₀/log log H → ∞,
    Wₛ/[H^((s−1)/2)(log H)^((s+3)/2)] → ∞  for every integer s≥2.

These conclusions include irrational centres and paths with no square-root-sized selected prime. The stronger rational estimate with H^(s−1)(log H)² is already in the rational full-window paper (b75e98aa090a459be313f3f7b4db1d7f59d6cc1b). None of these necessary conditions establishes the presence or absence of a finite positive derivative.

## Dispersion of individual prime patterns

Let R_H=φ(m)/m. For every fixed bounded interval K the full-to-prefix endpoint transfer (55e615e74b9ff8948a991a66d874e21dd58aac12) changes P(X∈x+K/H, A) to P(R_H∈x+K/H, A) by o(1/H), uniformly over prefix events A. In particular H P(R_H∈x+K/H)→L|K|. The largest normalized atom in |R_H−x|≤C/H tends to zero for every fixed C. Partition [−C,C] into finitely many closed intervals of length ≤δ, apply the preceding limit to each, then let δ↓0. A finite bound on the number of possible reduced labels therefore forces vanishing total normalized mass there. Each ratio has at most one squarefree label, since the largest prime of two distinct supports after cancelling their intersection divides the denominator of only one side of the asserted equality.

Use normalized weights wₘ=H V(H)/φ(m), V(H)=∏_{p≤H}(1−1/p)≍1/log H. The rank estimate in prime-intensity-tilt.md yields 2^ω(m) ≫_{x,C} log H throughout this window. Each odd selected prime contributes at least one factor 2 to φ(m). The common divisor g of m and φ(m) is squarefree, so 2^{ω(m)−2} divides c whenever ω(m)≥2. All such c share a power-of-two divisor M≍_{x,C}log H, for example the largest power of two below a sufficiently small positive multiple of log H.

Distinct labels c/d, c'/d' satisfy |c/d−c'/d'|≥M/(d d'). Thus for fixed A≥1, the number with d≤A√(HM) in the window is O_C(1+A²). Their total normalized mass tends to zero by dispersion. This proves the denominator assertion for prefix conditioning, and makes those labels negligible for all further conditional events.

## Successive denominator weights

For completeness, write m₀=m. Since dᵢ divides mᵢ squarefree, peeling dᵢ gives mᵢ₊₁=mᵢ/dᵢ with Euler ratio cᵢ/φ(dᵢ)=cᵢ₊₁/dᵢ₊₁. Thus m₁=g and all later dᵢ are disjoint factors of g. Since cᵢ/dᵢ≤1, the product of d₁,…,dₛ is at least ∏_{i=1}^s cᵢ=c^s/Wₛ. This proves gWₛ≥c^s. Moreover gcd(d,φ(d))=1 because any prime in the reduced denominator has not been cancelled from the squarefree m and cannot divide φ(m). Since c≍_x d, uniformly in the window,

    wₘ/Wₛ ≪_{x,s} H/[d^(s+1) log H].

For D<d≤2D there are O_C(1+D²/(HM)) labels, by the same spacing. Sum over doubling D starting at D₀=A√(HM). For s≥2 this gives

    Σ_{d>D₀} wₘ/Wₛ ≪_{x,C,s} H/(log H) [D₀^(−s−1) + D₀^(1−s)/(HM)]
       ≪_{x,C,s} A^(1−s) H^((1−s)/2)/(log H)^((s+3)/2).

For any fixed multiple of the stated Wₛ threshold, multiply by that threshold and bound the normalized weight on its sublevel set. The small denominators have vanishing mass for each fixed A. Take the limsup as H→∞, then A→∞. This proves the higher-layer assertions.

For s=1 fix A=1. On √(HM)<d≤HM summing the same bounds gives O(1/(M log H)+1/M), which is o(1/log log H). Discard m>N=exp(4(log H)²/log log H). To see its normalized mass is negligible, take θ=(log log H−2log log log H)/log H. Rankin's bound gives

    Σ_{m>N,P⁺(m)≤H, m squarefree}1/φ(m) ≤ N^(−θ)∏_{p≤H}(1+p^θ/(p−1))
        ≤ H^(−4+o(1)),

since H^θ=log H/(log log H)² and Σ_{p≤H}1/(p−1)=O(log log H). For D≥HM and D≤N, each d∈(D,2D] has O_C(D/(HM)) possible numerators divisible by M in the window. Only o(D) integers in this dyad have gcd(d,φ(d))=1, uniformly as its lower endpoint tends to infinity. An elementary proof: choose finitely many odd primes ℓ with ∏(1−1/ℓ)<ε. For each such ℓ choose finitely many q≡1 mod ℓ for which ∏(1−1/q)<ε/(number of chosen ℓ), using divergence of the prime harmonic sum in a fixed reduced progression. A cyclic d avoids every ℓ, or contains one ℓ and avoids every corresponding q. The fixed residue-class union has density ≤2ε, independently of D. Then ε↓0. Therefore these large dyads contribute o(1/(M log H)) each. There are O(log N) dyads and the resulting inverse moment is o(1/log log H). As before the discarded small denominators have vanishing normalized mass even without multiplying an inverse-moment bound. For each fixed B>0, the normalized mass on J₀≤B log log H tends to zero.

Finally transfer each prefix sublevel event by 55e615e74b9ff8948a991a66d874e21dd58aac12, and divide by H P(X∈x+I/H)→L|I|.

## A subsequence independent of density at an irrational

If x is any irrational interior point, C>0 is fixed and s≥2 is an integer, there exist arbitrarily large H with

    Σ_{|R_H−x|≤C/H} wₘ/Wₛ = o(H^((1−s)/2)/log H)

along one sequence. Here bounded rank cannot approach x. A sequence of products of at most r factors has a subsequence with each ordered prime constant or tending to infinity, padding with factors equal to one if needed. The limiting product is rational. Hence for every fixed power of two M all close enough reduced numerators are divisible by M. Choose a convergent a/q to x/M with q arbitrarily large and H=q²/M above that threshold. For any label in the window, c/M divided by d is within C/q² of x/M. If it equals a/q then d=q by coprimality. Otherwise 1/(qd)≤(C+1)/q² by the ordinary convergent error bound and the integer determinant. Thus d≥q/(C+1). The earlier dyadic sum now gives O_{x,C,s}(H^((1−s)/2)/(M^((s+1)/2) log H)), without a discarded atom or a tangent hypothesis. Let M run through increasing powers of two and choose the respective q sufficiently large.