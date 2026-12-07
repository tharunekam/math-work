# Order 49, exact energies 46, 48, 50, 52 and 54

Run `node run.js --full-inputs 46 48 50 52 54` from this directory. The command verifies the pinned natural comparator, the geometry, the order-49 generated sources and data, both original assignment-price tables and the reflection lower ladder; it then regenerates the local moment inputs and the full variance partition. `node run.js 46 48 50 52 54` gives a shorter replay from the checked-in original input tables. Both commands compare the full five-field result on every leaf to the archived table, check each shared endpoint, and repeat the strict integer comparison. All dependencies are included and Node's built-in modules suffice. The physical labels are 1 through 48 and the original diagonal stays zero. Every labeling at each stated energy is covered.

| Energy | Original coarse intervals | Final closed intervals | Unresolved | Smallest lower in units of 10⁻⁷ | Natural upper in units of 10⁻¹² | Strict margin in units of 10⁻¹² |
|---|---:|---:|---:|---:|---:|---:|
| 46 | 16 | 16 | 0 | 11933998 | 1193333115437 | 66684563 |
| 48 | 16 | 16 | 0 | 11935857 | 1193333115437 | 252584563 |
| 50 | 16 | 16 | 0 | 11934925 | 1193333115437 | 159384563 |
| 52 | 16 | 76 | 0 | 11933354 | 1193333115437 | 2284563 |
| 54 | 16 | 46 | 0 | 11934799 | 1193333115437 | 146784563 |

The variance domain for all five rows is the entire interval [0,668213]/10⁶. At energy 52 the only coarse intervals requiring subdivision are numbers 7, 8, 9 and 10 (zero indexed), which together cover [280000,440000]/10⁶. At energy 54 they are numbers 8 and 9. Each split gives 16 adjacent closed intervals of equal width. The capacity/Frobenius tangent experiments do not enter either bound.
At energy 50, all 16 original coarse intervals pass directly with the individual stochastic scale bounds in individual-scale-proof.md.

Energy 48 also passes on each of the 16 original coarse intervals. Its coordinate boxes use the two exact refinements in reflected-boxes.md.

At energy 46 every original coarse variance interval passes. The program keeps the unconditional physical-box lower or a partition of the raw gradient into consecutive intervals, then verifies the smaller certified lower over all gradient cases. The case extending to +infinity is explicit, with the existing raw-gradient lower covering the lower end. All 16 per-variance records are in atlas-46.json.
