# Signed local profile at the first integer threshold of the Euler prime tail

Use the notation Y_Q, Z=Q(Y−Y_Q), J_p=Q log(p/(p−1)), and λ=1/log Q of euler-tail-integer-layers.md (c2c0dc3fb3b8278760133f0ec46ab78d59b5a577). If η=Q^{−α+o(1)} for fixed 0<α<13/30, then for every fixed bounded interval I,

    P(Z∈1+ηI)/(ηλ) → [α |I|+|I∩(−∞,0]|]/(1+α).                 (1)

In particular, the normalized mass of the interval immediately to the left of 1 tends to 1 for a unit window, while its right-hand counterpart tends to α/(1+α). The tail comprises all primes strictly above Q. The threshold 1 is the limiting largest rescaled single jump. Ordinary derivative questions at a fixed centre of the full law involve contributions from all moving prefixes.

**Size of the small-jump sum.** Fix a sufficiently small dyadic δ>0, and set S_δ=Σ_{J_p≤δ} B_p J_p. Then for each fixed c>0,

    P(S_δ≤cη) → 1/(1+α),       E S_δ → 0.                           (2)

By independence, the chance of no mark with cη<J_p≤δ is the ratio of two Mertens products: the primes involved have endpoints asymptotic to Q/δ and Q/(cη), and the limit is 1/(1+α). A mark there would give S_δ>cη. Conversely exclude every mark with cη/2<J_p≤δ. Independently, E S_{cη/2}≪η/log(Q/η), so the smaller marks sum to at most cη with probability 1−o(1). The mean assertion follows from the same prime tail bound at δ. Consequently for any fixed constants 0<ε<M, the event εη<S_δ≤Mη has probability o(1). This is a statement about the distribution of S_δ/η on the compactified half-line, with mass 1/(1+α) at zero and the remaining mass at infinity; its unscaled value tends to zero in probability.

**One large jump.** Call J_p>δ large. The contribution of at least two such marks to a hit of 1+ηI is O_{I,δ}(ηλ²): remove a large marked prime by its odds, keep at least one other and use the uniform local prime bound in the cited paper. The event with no large marks contributes o(ηλ). Indeed, after removing a mark of the largest occupied dyad (t/2,t], t≤δ, the remaining sum of jumps ≤t must exceed 1/2 for large Q. The odds of a compatible mark are O_I(ηλ/t); the truncated Chernoff bound for the remaining sum is O(λ^{1/(4t)}). Sum this over t=δ 2^{-j}.

With exactly one large mark, condition on T=S_δ. Multiply the resulting odds sum by the no-large-mark probability 1+O_δ(λ). The permissible J_p form the interval (1+ηI−T)∩(δ,1]. If 0≤T≤ρ with ρ small and fixed, the local prime number theorem, including clipping at 1, gives uniformly

    [sum of odds over compatible p]/(ηλ)
      = (1+O_I(ρ)) · length((I−T/η)∩(−∞,0]) + o(1).                (3)

To check endpoint uniformity, intervals of length at least εη have the uniform transformed-prime PNT with exponent strictly greater than 17/30 in the prime coordinates, since α<13/30. Shorter clipped intervals are contained in a jump interval of length εη and cost O_I(εηλ) for fixed ε. Let ε decrease after Q increases. Restriction p>Q shifts the ideal edge at J=1 by only O(1/Q) in the inverse real-coordinate formula, which is o(η); it follows by the same clipping sandwich. The Jacobian factor on this range is 1/J=1+O_I(ρ+η). At every T the normalized compatible odds are bounded by O_{I,δ}(1). Thus T>ρ contributes o(1) for each fixed ρ, by (2).

The bounded continuous function L(t)=length((I−t)∩(−∞,0]) on t≥0 equals |I∩(−∞,0]| at zero and |I| for sufficiently large t. Its expectation at T/η tends by (2) to [|I∩(−∞,0]|+α|I|]/(1+α). Use (3), then let ρ→0. This proves (1). Any choice of closed or open endpoints follows by enclosing I between fixed enlarged and shrunken intervals and taking limits.