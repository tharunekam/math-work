# Explicit constants for the unrestricted four-thirds bound

The local proof in UniformFourThirds.md permits L³≤2^80 X when |U|≤m. For L<512 this is immediate since X≥1. Otherwise at least mL²/8 triples survive: the original count is at least mL²/4, the three low-site losses total at most 3mL²/256, and the two-site multiplicity loss is at most 33mL²/512. Each retained u has at least L/512 other rows. The lower path count is therefore at least mL³/4096. The upper count is ≤512√2 A E(V)≤1024 A E(V), so mL³≤2^22 A E(V).

At K=256, (4) and the second-endpoint bound before (5) give E(V)≤(1+24K²)ΣB≤2^21 ΣB, since B(e,f)≥1. Integral comparison gives ζ(1+1/t)≤1+t and ζ(2)<2. Thus A≤3(X/m)^(1/2); the eighth moment of σ₋₁ is at most 9^8 X and the eighth bivariate moment of τ(gcd) is at most 2^256 X². The sum of B^4 over the complete X×X square is ≤9^4 2^128 X². Hölder gives Σ_{D²}B≤9·2^32 X^(1/2)m^(3/2). Combining yields L³≤27·2^75 X<2^80 X.

Take L=2 ceil(2^26 X^(1/3)). Then L³≥2^81 X and L≤2^28 X^(1/3). The dyadic sum up to 2^ceil(log₂ n) is bounded by 2^(4/3)n^(4/3)/(1−2^(−4/3))<8n^(4/3). Consequently the slot width F(n) is ≤2^31 n^(4/3) for every n≥1. This numerical constant is deliberately not optimized; it makes all quantifiers and constants explicit.
