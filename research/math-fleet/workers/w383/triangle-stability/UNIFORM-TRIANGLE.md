# A uniform estimate for every initial row white to the left

For a Rule 30 orbit (x), let M(N) count white cells at physical sites −t through t in rows 0 through N−1. Fix any initial bits at the nonnegative sites. Assume every strictly negative site is white. The time threshold in the triangle excess estimate can be chosen before these initial bits are specified.

Choose R₀=C₀=0. From R=Rᵢ set P=2^(R+8), then set

    Rᵢ₊₁ = R + 2P + 1
    Cᵢ₊₁ = Cᵢ + (R+8)P + R + 3P + 1.

Let B(N) count the true seven-site defects at every anchor −t through t. For every m and every N,

    mN ≤ 2B(N) + Cₘ.

Indeed the period h of the first R+7 moving sites satisfies h≤P, is a power of two and settles by (R+8)h. In the fixed band of 2P+1 anchors beginning at R, rows t,t+h cannot both be free of defects on all 2h+1 first anchors. Once t≥(R+8)P+R+2P+1, every selected anchor lies in the physical triangle. Counting these pairs permits each interior row to be charged twice. Thus a band contributes at least (N−(R+8)P−R−3P−1)/2 total defects, and the deterministic bands are disjoint. The bit pattern can change h but cannot change either Rᵢ or Cᵢ.

The seven-site triangle inequality then gives, for every integer K≥0 and every N≥2C_(15K+233)+105,

    5M(N) ≥ 2N² + KN.

The uniformity also holds for the iterated-logarithm rate explained in TRIANGLE-EXCESS.md. This covers the registered single black cell. It gives a statement about the total two-dimensional white count. The frequency of the central column remains open.

## Verification

The three assertions in UniformTriangle.lean reduce the finite band packing, defect count and white count to the same pinned finite-rank and moving-prefix declarations as the actual singleton wrapper. The CI job records individual axiom reports and complete stdout. A staged source or queued job does not constitute kernel acceptance.
