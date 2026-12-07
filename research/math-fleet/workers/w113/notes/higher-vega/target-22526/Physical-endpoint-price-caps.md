# Arbitrary physical endpoint choices enlarge both priced independence regions

Every real weighting on original Vega16 support **22526** whose maximum independent mass is at most **31/80** admits a sparse half of unordered energy at most **1/50**. The three outstanding price representatives give the stronger **999999/50000000** throughout their respective closed mass ranges. U2 and its physical reflection U32 reach 31/80. U34 reaches **11/28**. The remaining 79 representatives retain their original weak upper bound.

| Price region | Generator count | Physical halves | Mixed controls | Endpoints chosen outside the pair of inherited orders |
|---|---:|---:|---:|---:|
| U2 | 3560 | 131720 | 6338580 | 62 |
| U34 | 4486 | 148038 | 10064341 | 51 |

A conditional lottery outcome at a capacity generator may use *any* physical half. The sparse overrides in the certificate encode an original subset filled to capacity and at most one additional pivot. The independent checker reconstructs every coordinate as an integer, checks the half-mass equality and capacity box, and rebuilds all physical ordered adjacency products. With the original common lottery fixed, each outcome at an arbitrary point is the convex combination of its chosen physical halves at the generators. This proves feasibility for arbitrary real weights throughout each clipped region.

After subtracting the definite uniform margin and the signed squares inherited from the previous proof, all off-diagonal mixed residuals and all diagonal residuals pass. There are 504 changed signed-field rows on U2 and 563 on U34. Their real interpolations can have either sign since the final certificate adds their squares. The independent verifier checks the generator set against the original physical polytope and recomputes all **16,402,921** mixed coefficients.

Reproduce with `python verify_transported_caps.py price-cap-milestones.json` in this directory. The sources use Python, NumPy and a C++17 compiler. The recorded exact arithmetic, including positive diagonal margins, is in `price-cap-milestones-replay.json`. The verifier remains compatible with the [previous caps and proof of normalization](https://github.com/tharunekam/math-work/commit/4e34c6f5a297fe3c084de6966da80ba5d147824b). The evaluated intermediate caps 193/500 and 51/130 are contained in the two regions stated here.
