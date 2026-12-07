# Three coefficients one below a square

For integer roots (2 ≤ A < B < C ≤ 3500), put (a=A²−1, b=B²−1, c=C²−1). Among all these models, exactly one has four or more positive inputs (x ≤ 16000) at which ((1+ax)(1+bx)(1+cx)) is a square.

| Coefficients | Positive input | Positive ordinate |
|---|---:|---:|
| (8,35,770883) | 1 | 15804 |
| | 28 | 2182725 |
| | 118 | 18844245 |
| | 2753 | 2122240900 |

This model is absent from the pinned 457-model ledger. The four displayed inputs also exhaust its positive inputs without a height bound, by a separate eight-square-class application of the existing effective Pell-orbit fixed-model solver. The verifier here proves the finite all-model census and checks the four displayed ordinates. The separate fixed-model run uses `sadowski-special-fibers/verify_generic_norm_cover.mjs` from the W122 tree with argument `[8,35,770883]`.

## Complete enumeration

Every model has the input 1. Fix a second height (x≥2). Write (N_A=1+x(A²−1)=d_A u_A²), with (d_A) positive squarefree. The condition on a triple is that (d_A d_B d_C) be a square. If a prime divides any (N_A), it cannot divide (x). A prime occurring in a kernel of an admissible triple must occur in exactly two of the three kernels. For those two distinct indices (A,B), it divides ((A−B)(A+B)). Therefore every prime in the three kernels is at most 7000.

For each prime (p≤7000) the verifier sieves the at most two roots of (A²≡1−x^{-1}\pmod p), omitting divisors of (x). It divides out the full power of (p) and records the parity of that exponent. An index survives exactly when its remaining cofactor is a square. The resulting table has every eligible kernel and 4,506,974 surviving index-height pairs.

For each possible smallest index (A) with (d_A>1), select its largest prime factor (p). Exactly one of the other two indices has that prime in its kernel. Enumerate the possible companion (B>A) in the residue classes (±A\pmod p), retain those with (p∣d_B), put (g=\gcd(d_A,d_B)), and look up the remaining kernel ((d_A/g)(d_B/g)). The third index exceeds (A) and differs from (B). Exactly one ordering of the companions arises this way. When (d_A=1) every unordered pair of equal kernels above (A) is a solution. This rule includes triples with all three kernels equal to 1.

The search made 4,874,736 companion comparisons and recorded 16,074 extra input-triple incidences. Exactly 72 models occur at two or more extra heights. Only the root triple (3,6,878) occurs three times. All intermediate individual values and kernels are within the exactly representable integer range. Potential kernel products above the largest individual value are discarded. The ordinate checks use integer arithmetic.

Run `node verify.mjs`. Its independent control directly tests all 465,075 height-triple combinations with (2≤A<B<C≤28, 2≤x≤160). The direct and sieved lists agree in all 42 incidences. The census was performed in V8. General research or publication priority for the displayed model has not been established.
