# Exact coverage for mask 22526

This snapshot reconstructs the three price flags for independent set 668 from the original extreme rays and inequalities. Every other maximum-independent-set representative in the physical mask 22526 forest already has a full certificate.

| Flag | Complete terminal regions | Remaining original regions | Actual half-selector tables | Exact mixed coefficients | Negative mixed entries covered by verified quadratic inequalities |
|---:|---:|---:|---:|---:|---:|
| 0 | 384 | 0 | 3588 | 5748884 | 18748 |
| 2 | 226 | 15 | 2639 | 1154991 | 4138 |
| 34 | 566 | 1 | 6464 | 2281774 | 12138 |

Flag 2 gains the complete original regions /45/41, /33/44, /44/33, /44/46, /33/39, /39/36 and /39/33. Flag 34 gains /53/56, /56/53 and /53/57. Its only remaining original region is /53/54 (395 generators). The direct checker evaluates each signed mixed term in the physical induced graph, after checking exact half mass and every coordinate bound at each extreme ray. It recreates every child of each geometric split. The manifest pins the physical root, price flag, exact original path and complete source bytes of each inserted region. Open subregions with partial progress are excluded from the table.

Run `node replay-central-components.mjs` in this directory. Across the full physical forest, 79 of the 81 symmetry representatives, representing 147 of 150 cones, have entire-region proofs. All 16 open regions in this snapshot lie in the two outstanding representatives.
