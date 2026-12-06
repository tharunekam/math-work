# Every band relabelling at orders 58, 59 and 60

Let D_ij=|i−j|, let f permute the nonzero distances and put A_ij=f(|i−j|), with f(0)=0. At n=58,59,60 the natural order is the unique permanent minimizer. The comparison retains the quantitative gain log(per A/per D)≥q/256, where L=Σ_d(f(d)−d)² and q=L/n².

Since L≡Σ_d(f(d)−d)=0 modulo 2, only even positive L require a strict comparison. Each of the three orders uses the 38 exact energies L=2,4,…,76 for its small-displacement part. The direct part starts at L=78. The integer assignment upper bounds cover every label permutation with the stated energy, including permutations with many moved bands.

| Order | Natural normalized upper | Smallest adjusted direct lower | Smallest positive local margin | Last direct L |
| --- | --- | --- | --- | --- |
| 58 | 1.192944595393 | 1.1929753 | .032515 | 164 |
| 59 | 1.192909868728 | 1.1930522 | .178728 | 186 |
| 60 | 1.192876480946 | 1.1938402 | .322868 | 194 |

The narrowest transition is in order 58. At L=76 the absolute local margin is .032515. At L=78 the adjusted direct permanent bound clears the exact normalized natural upper by .000030704607. For the large end of that order, 166/58²>.049 and the four additional reflection shelves cover [.049,.054] with minimum adjusted lower 1.194317. In orders 59 and 60 the next even L after the direct row gives q≥.054. The six common reflection shelves cover [.054,.126] with minimum adjusted lower 1.1950936; above .126 the checked endpoint capacity ladder applies.

Three signed comparisons enter the calculation. The scaling adjoint moves the first-order dependence on the unknown Sinkhorn scale into an explicit lag functional of f. The Frobenius cross estimate controls the paired raw perturbation and the scaling error by the actual increments of the natural lag vectors. The second-moment assignment prices the capacity and positive second-trace polynomial term simultaneously for the same permutation. Their mathematical derivations are in natural-adjoint-schatten.md, correlated-raw-variance.md and joint-capacity-second.md. The finite positive margins use the full original integer distance matrices, their calibrated natural permanents and exact first-cofactor arrays.

Run `node cutoff-58-60.js` in the W853 asymptotic directory. An optional order argument restricts the certificate to one of 58, 59 or 60. The entry builds the per-order kernels in a temporary subdirectory, checks the complete natural inputs and all assignment tables, checks the exact small and direct lattices, then verifies the reflection and capacity ranges. The probability-free certificate uses outward rational interval arithmetic. Floating-point proposals for the natural vector, adjoint and assignment potentials are verified through integer bounds. The bundled receipt uses the joined output from the actual native subchecks; its order, energy and strict-inequality gates were additionally rerun independently.
