# Weighted zero-entry expansion without any rank assumption

Let p≥43 be prime, and use the closed neighborhood from zero-mask-all-levels.md. Attach an integer score k to every zero-entry element of PGL₂(𝔽_p). Ordinary elements receive 43. For each exceptional element take all rational primitive matrices M from the canonical 49,170-entry list that reduce to it, and give it the minimum applicable score from the table.

| Absolute determinant | 1 | 2 | 3 | 4 | 5 | 6 | ≥7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Score k | 34 | 37 | 40 | 42 | 42 | 41 | 43 |
| Rational exceptional classes, both signs | 100 | 280 | 360 | 504 | 360 | 856 | 46,710 |

For every m divisible by p and every subset X of SL₂(ℤ/m) whose reduction modulo p is contained in the projective zero-entry surface,

    17 |N(X)| ≥ ∑_{x∈X} k(x mod p).

The same statement holds projectively. It applies to different matrices in the same residue fiber and does not require X to lie in a word sphere. The baseline 2 remains sharp at every p. The varying scores quantify where the additional expansion is lost.

At m=p, multiple rational labels at a point can only reduce the sum of the losses when each point is counted once and assigned its worst score. Each projective class has at most two signed lifts in SL₂(𝔽_p). Thus for z signed zero-entry points belonging to any set F,

    17 |N(F)| ≥ 43 z − 12,472.

The constant is twice 6,236, the exact sum of (43−k) across the rational list. For p≡3 modulo 4 it improves to 6,236: at each absolute determinant half the primitive rational classes have each determinant sign, and exactly one of the two signs has square determinant modulo this prime. For an actual terminal sphere of size f the sufficient condition for nonrise is 43z−12,472≥34f, or 43z−6,236≥34f in the latter congruence class. The stronger rank-specific theorem without an additive loss applies to the large prime and rough composite levels in zero-mask-actual-ranks.md.

## Finite certificates and coverage

Ordinary sources use their original integer weights w (demand at least 43 and target capacity 17) without scaling. On the rational patch keep these same exterior weights as reservations. Separate the rational graph by the absolute determinant of the primitive integral representatives, which the marked left/right operations preserve. At each of the 197 determinant magnitudes, use exact integer flow to give every rational exceptional source its stated score with residual target capacities. All 49,170 sources receive their required supply, totaling 2,108,074 tokens. The verifier checks the individual source and target loads.

Whenever the rational target directions and exterior labels specialize faithfully, the identical allocation works in the finite field. This includes every prime greater than 2083 and all further primes certified free of the relevant collisions by zero-mask-all-levels.md. Where collisions do occur, the modular verifier deduplicates the exceptional sources, assigns the minimum score over each fiber, computes the residual capacities in the actual finite projective group, and verifies the resulting modular flow. All 233 residual primes above 99 and every prime from 43 through 97 meet their target. Across those 245 successful finite fields the exact total is 485,478,500 tokens. At 17,19,23,29,31,37,41 the particular score table and exterior reservation fail to saturate the direct modular networks. The separately proved arbitrary-subset factor 2 still holds for them.

To reproduce, first check the all-level classification with `node verify-zero-mask-all-levels.mjs classify`. Then `node verify-zero-mask-weights.mjs` replays the rational allocations and all 252 modular networks, including the seven diagnostic cases. An optional prime argument selects one modular network. The exact finite output is in zero-mask-weighted-results.json. These are reproducible integer checks, with no Lean receipt for this entire weighted theorem.
