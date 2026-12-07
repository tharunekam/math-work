# A direct monochromatic window for Erdős 138

The registered proposition is H2 in canonical reduction `Erdos138.erdos_138.variants.upper.R2` (Git blob `f6d591ff53fe0549f56226298e4c16884b015b44`). Write T₀(x) = x and Tₕ₊₁(x) = 2^Tₕ(x). Its ambient interval has size T₅(k+9).

A monochromatic progression is a sufficient witness for the local regularity conclusion. Take δ = 1 when its colour is zero and δ = 0 for the other colour. The supported balanced function then vanishes throughout the whole prime cyclic group, so the cube sum is zero and its registered threshold is strictly positive.

## Required progression length

Put A = 1024k2ᵏ. The prime p = P+1 must satisfy A ≤ p ≤ 4M and 2M < p. Since A is composite for k ≥ 3, p > A and M ≥ 256k2ᵏ + 1. In fact the smallest feasible M is ⌈p₀/4⌉, where p₀ is the least prime greater than A. At k = 3, 6, and 7 the respective lengths are 6149, 98311, and 229379. Bertrand's postulate gives a sufficient choice M ≤ A/2 by taking a prime A < p ≤ 2A and M = ⌈p/4⌉.

The index in the registered conclusion starts at 1 and uses a natural affine intercept. An arbitrary progression whose first term is smaller than its common difference can lose one endpoint when put into this form. A monochromatic progression of length M+1 always suffices.

## Published upper bound versus the host

Gowers' Corollary 18.7 gives W₂(m) ≤ T₅(m+9). The number of arrows is explicit in the paper. Substitution at any admissible M gives T₅(M+9) > T₅(k+9). Even the optimistic hypothetical estimate T₄(M+9) would require M+9 ≤ 2^(k+9) = 512·2ᵏ. The lower bound M ≥ 256k2ᵏ + 1 already exceeds that for every k ≥ 3. At k = 6 the comparison is 98320 versus 32768. These inequalities concern the published guarantee; they give no lower bound of this size for W₂(M). [Gowers, Theorem 1.3 and Corollary 18.7](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/sz-thm-gowers-proof.pdf)

Leng, Sah, and Sawhney improve the progression-free density estimate for each fixed length. Their Theorem 1.1 chooses a length-dependent exponent and suppresses a length-dependent multiplicative constant. The concrete cutoff in the registered variable k cannot be obtained just by substituting the window length in that theorem. The OpenAI Lean formalization selected for Erdős 159 proves the reciprocal-sum consequence and its scope documentation distinguishes this from its paper's quantitative extremal bound. [Leng, Sah, and Sawhney, Theorem 1.1](https://www.mit.edu/~asah/papers/2402.17995.pdf) · [Erdős 159 formalization scope](https://github.com/openai/math/blob/main/lean/docs/159.md)

## Existing upstream Lean results

The accepted `Erdos138.monoAP_guarantee_set_nonempty` proof (blob `e787a9c1d0bad18fb0e416468c456c721e4dceaa`) obtains an existential finite dimension from Hales–Jewett. It supplies the ambient length 1 + card(ι)·m without a numerical estimate for card(ι). The earlier R1 reduction (blob `d909155bdec7f3818a6e39b3eb958a74b3fcba46`) proves the five-exponential conclusion by assuming generalized von Neumann control and a quantitative higher-order density increment. Its proven counting and partial structural descendants do not give an unconditional sharper two-colour van der Waerden bound. The upstream Erdős 499 theorem named vanDerWaerden is the permanent inequality for doubly stochastic matrices.

The accompanying `MonoAPBudget.lean` checks the two strict tower comparisons using only the natural-number data of the registered window. It is a research obstruction to this shortcut. The original cubic density-increment proof remains the active publication candidate.
