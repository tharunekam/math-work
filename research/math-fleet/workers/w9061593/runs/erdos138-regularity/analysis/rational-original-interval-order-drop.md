# Rational threshold for the genuine real order drop

Continue the notation of real-original-fourth-moment-order-drop.md. The interval coefficient admits the entirely rational upper bound
```
λ ≤ min(1/2, M/p − M(M²−1)/(3p³)).
```
In particular, whenever M≥2 there is a strict gain over the naive interval support fraction, at every eligible odd prime and all cube orders. This yields rational finite threshold and comparison certificates without evaluating any transcendental function.

Write c=(M−1)/2. At a maximal nonzero mode the geometric sum is real after rotation and equals ∑_{j=0}^{M−1} cos(2π(j−c)/p). For |x|≤π, the elementary estimates
```
2x²/π² ≤ 1−cos x ≤ x²/2
```
follow from concavity of sine on [0,π/2] and |sin y|≤|y|. Since ∑(j−c)²=M(M²−1)/12, normalization gives
```
M(M²−1)/(3p³) ≤ θ−λ ≤ π²M(M²−1)/(12p³).
```
The alternative λ≤1/2 follows from the conjugate pair total Parseval mass (also from extending the real row by zero to the full group). For each original derivative g the derivation at its raw fourth moment is valid with any such rational upper bound U: its squared zero coefficient z is at most its squared L² energy v, and the bound Uv²+(1−U)z² is increasing in U. Apply the amplitude cutoff to z² only after this choice. Thus (1) and (2) in the earlier note hold with U in place of λ. They give a uniform positive next-order lower bound when η^{2D}>U(δ(1−δ)v_I)^D. For M≥2 and M/p≤1/2 this improves the support-only boundary by an explicit positive rational amount.

The companion exact integer replay evaluates Σ_{u}(Σ_x g(x)g(x+u))² for every selected actual row and real coloring. The two lower-order terms directly use (Σ_x g²)² and (Σ_x g)² with the correct powers of p. Every choice in the replay is deterministic; no Fourier rounding enters these comparisons.
