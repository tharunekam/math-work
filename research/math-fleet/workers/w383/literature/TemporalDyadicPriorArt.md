# Prior source and scope of the temporal Walsh criterion

Wolfram Institute's Rule30PrizeKit already formalizes the split into Rule 150 and the adjacent product. CenterFormulas.duhamel applies that split for arbitrary time and seed, and center_duhamel gives the single-seed center as a sum of nonlinear sources. Its linear background contributes 1 at the center for every time. W383's dyadic gate is the specialization to a time increment 2^k, evaluated by a four-child recursion and then used to pair actual temporal signs. Its introduction is not a new discovery of the nonlinear decomposition.

The sponsor's AlgebraicDegree.walsh_center_eq_zero is a Walsh transform over the 2t+1 initial cells at fixed time t. Its cancellation uses the leftmost input. W383's finite cube instead holds the input fixed at the single seed and takes Walsh coefficients in the binary digits of the time index. For comparison, the left-permutive linear Rule 150 also has the stated initial-input cancellation. Its singleton evolves symmetrically, so at the origin the XOR of the symmetric neighbors cancels and its center stays black for every time. This shows precisely why the initial-input theorem alone cannot prove temporal balance.

Immutable sponsor sources at <https://github.com/WolframInstitute/Rule30PrizeKit/tree/b388c9f17e1091323cd7f8d31d58ca67730a2c6e>:

- equivalents/Rule30Equivalents/CenterFormulas.lean — Git blob 4cc0e4024f85f9b220d6ea51e8cd5436e8130bbc — <https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/equivalents/Rule30Equivalents/CenterFormulas.lean>
- equivalents/Rule30Equivalents/AlgebraicDegree.lean — Git blob 39bb637e9a50b84576f3a9d94a4afe896341be05 — <https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/equivalents/Rule30Equivalents/AlgebraicDegree.lean>
- equivalents/CATALOG.md — Git blob 30080da0d822e63a6063e6063076b3a6e3dbe4c3 — <https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/equivalents/CATALOG.md>

## A centered sufficient spectral condition

On the first N=2^K center bits let h be their ±1 sign function. Put a probability distribution on Walsh characters β by the mass |Σ_t h(t)(−1)^{β·t}|²/N². Let J be the Hamming weight of that character. The cube adjacency operator A has eigenvalue K−2J in this basis. Define μ=E[J] and V=Var[J]. If d(t) is the sign-flip degree, then K−2d(t)=h(t)Ah(t); consequently the mean of d over the vertices is μ, and its variance is V, by the first two adjacency moments. In particular μ is the average influence summed over the K directions.

For any n≤N the signed-degree cut inequality and Cauchy–Schwarz now give

    μ |∑_{t<n} h(t)| ≤ √(nNV) + 2^K−1.

For N/2≤n≤N and μ>0, the absolute relative bias is at most √(2V)/μ+2/μ. Thus μ→∞ and V=o(μ²) over these **complete cubes** suffice for the registered all-prefix density claim. This improves the fixed center K/2 energy criterion when the Fourier levels concentrate elsewhere. For example, on the Thue–Morse sign sequence all weight occurs at J=K, so this condition handles it while the uncentered adjacency energy is exactly K²N. A constant sign sequence has μ=0 and falls outside this assertion. This is a sufficient condition; its asymptotic hypotheses are open for the Rule 30 one-seed time trace.

The temporal-dyadic/two-bit-spectrum.json data allow the mean and variance to be recomputed exactly from integer masses; the direct computations there check both the cube adjacency and Walsh forms without a fitted model.
