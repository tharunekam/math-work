# Kernel-checked slope collisions for every contiguous run

Let K be a field of characteristic two with 2^m elements. For each integer k with 3≤k≤2m−2 there are different units u and v with

    Σ_{i=0}^{k−1} u^(2^i−1) = Σ_{i=0}^{k−1} v^(2^i−1).

The exact public Lean theorem is A401119.MersenneAllRuns.slope_collision. Its assumptions are hcard : Fintype.card K=2^m, hk : 3≤k and hkm : k+2≤2*m, together with Field, Fintype, DecidableEq and CharP K 2. It returns explicit existential unit witnesses. This statement covers every k in the interval irrespective of parity or invertibility of the associated integer exponent.

The proof realizes these expressions as slopes of binary linearized polynomials on the half-field. Injection forces the monic characteristic determinant to be X^(2^m−1)−1 after its zero diagonal coefficient has been normalized. Distinct binary masks identify each proper principal minor with a vanishing coefficient. The allowed backward cyclic steps on an arithmetic progression give a nonzero permutation minor for the long interval. Transposition gives the same obstruction for the forward interval after removing the X coefficient. For k>m the finite-field Frobenius identifies the repeated part of the partial trace and characteristic two cancels it.

Use the nine modules in MERSENNE-COMPLETE-KERNEL.json in the listed order at their canonical paths. The immutable diagnostic input at commit 24c9d3308aa96350f83487acc684ccb3fa707aea contains the exact same files under h4-minpoly-diagnostic/inputs. The exported top module imports only MersenneDetDegree, MersenneDetRoots, MersenneLinearColumns, MersenneSlopeImage and MersenneCycleMinor. Its native Lean 4.33.1 run at the public canonical module path exited successfully and wrote a nonempty object. Every printed theorem in the top module depends only on propext, Classical.choice and Quot.sound. The transcript includes Lean style-linter suggestions. The same mathematical result on actual monomial differentials follows upon lifting the three half-field tags provided by the additive slope relation and obtaining two inputs per tag in the quadratic extension.

MERSENNE-EVERY-EVEN-DIMENSION.md gives the mathematical derivation and its relationship to prior work on this power family.
