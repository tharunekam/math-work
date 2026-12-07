# Ternary diagonal completions of Paley(17)

Over the field with three elements, the smallest possible rank of the 17-by-17 matrix with the fixed off-diagonal 0/1 adjacency values of Paley(17) and arbitrary diagonal is **13**. Exactly 4,216 diagonal assignments have this rank, distributed over 36 affine orbits. One such diagonal, in vertex order 0 through 16, is `[2,2,2,0,1,2,1,1,0,0,1,0,0,0,0,0,0]`.

| Rank | Assignments | Affine orbits |
|---|---:|---:|
| 13 | 4,216 | 36 |
| 14 | 252,467 | 1,903 |
| 15 | 5,598,202 | 41,505 |
| 16 | 41,798,496 | 308,380 |
| 17 | 81,486,782 | 600,271 |

The computation covers all 129,140,163 assignments. Every one of the 136 affine permutations was tested against the actual adjacency entries. The number of visited orbits agrees independently with Burnside's formula: 952,095.

Every representative was ranked by two algorithms. The first uses two 17-bit row masks for the 1 and 2 entries and ternary Gaussian elimination on the entire matrix. The second splits off the fixed integral 8-by-8 unit minor, forms its Schur complement from the independently checked integer inverse, and performs scalar modular elimination on the remaining 9-by-9 matrix. Their ranks agreed in all 952,095 cases.

Run `node paley-ternary-diagonal-census.js` in this directory to reproduce the complete JSON. This is an exhaustive computational receipt. The separate integer certificates and Lean sources for the uniform, real, and binary conclusions are tracked in paley-diagonal-completions.md.
