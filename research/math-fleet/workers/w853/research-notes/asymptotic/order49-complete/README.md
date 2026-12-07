# Unique minimum at order 49

For the 49 × 49 zero-diagonal symmetric Toeplitz matrix assigning each number 1,…,48 to one distance, the natural assignment is the unique permanent minimizer.

Write f(d) for the label of distance d. The integer L=Σ_d(f(d)−d)² equals 2Σ_d d(d−f(d)), since f permutes 1,…,48. Thus the identity has L=0, and every other assignment has a positive even L. The attached ledger covers all 69 such integers from 2 through 138 in separate fixed-energy comparisons; the final comparison handles every L≥140. Each comparison proves strict separation in its original units.

The initial comparator covers L=2,…,30. Supporting-plane or exhausted graph comparisons cover 32,…,44. A continuous-interval proof covers 46,48,50,52,54, respectively with 16,16,16,76,46 passing leaves on the entire scaled variance interval [0,668213]. The natural normalized permanent is at most 1193333115437 × 10⁻¹². At L=52 the smallest continuous leaf exceeds this upper bound by 2284563 × 10⁻¹². Finite terminal graphs cover 56,…,64. The direct comparisons cover 66,…,98 and 100,…,138. The factor 100000 converts lower endpoints expressed in ten-millionths to trillionths. Supporting-plane log gains use their own positive-zero comparator.

Write q=L/2401. The high-energy weighted shelves cover .058≤q≤.126, the three static capacity shelves cover .126≤q≤.180, and the reflection bound applies to all L≥432. Both joins hold over the integers, since 140000≥58·2401 and 432000≤180·2401. The original high-energy program recomputes all three sets of bounds.

## Replay

Run `node reconcile.js` to hash the 70 original receipts, check their individual endpoint and strict-comparison statements, and reproduce expected.json. Run `node reconcile.js --full` to invoke each original upstream calculation first, including all 20 original energy-44 graph cells, the five original-input continuous cases, and each of the eleven direct energies 100,…,120. The latter command includes expensive graph and integer-assignment computations. inputs.json lists every command and pinned file; sources contains the complete imported trees, with energy 44's sibling dependencies in their original locations. The order-49 result is a finite component of the unrestricted conjecture. This reconciliation itself is an exact arithmetic/software certificate; its entire --full command is provided for independent recomputation.
