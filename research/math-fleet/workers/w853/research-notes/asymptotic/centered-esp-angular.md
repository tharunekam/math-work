# A finite centered elementary-symmetric bound for the Gaussian remainder

For every 21≤n≤169, every 0≤k≤n and every complex vector z with Σzᵢ=0 and Σ|zᵢ|²=n, the verified bound is

    |e_k(z)|² ≤ 2.482198 binom(n,k).

Han and Niles-Weed, Theorem 1.1 of *Elementary Symmetric Polynomial Inequalities for Centered Vectors and Matrices* (July 2026, https://arxiv.org/abs/2607.23836), give a uniform constant 24 for all n. The following finite estimate reuses their saddle circle and gives an effective bound at the orders in the W853 calculation.

For 0<k<n set r²=k/(n−k), s=k(1−k/n). Cauchy's formula on |w|=r gives

    |e_k(z)| ≤ r^(−k)(1+r²)^(n/2) average_θ Q(θ),
    Q(θ)=∏ᵢ |1+r exp(iθ)zᵢ| / (1+r²)^(n/2).

Write xᵢ=|1+r exp(iθ)zᵢ|²/(1+r²)−1, for which Σxᵢ=0, and set A=Σxᵢ². A zero factor makes Q zero. Otherwise xᵢ>−1, and

    [x−log(1+x)]/x² = ∫₀¹ t/(1+tx) dt

is decreasing in x, using its continuous value at zero. Comparing each xᵢ to √A and summing therefore gives −2 log Q ≥ √A−log(1+√A). Thus Q ≤ f(√A), with f(t)=√(1+t)exp(−t/2) decreasing on t≥0.

In real coordinates, x(θ)=u+v cosθ+w sinθ and ‖v‖²+‖w‖²=4s. Project onto a left singular unit vector of the real n-by-2 matrix with columns v and w for its largest singular value R. After a phase translation and a possible change of sign of the projected coordinate,

    √A ≥ R|h+cosθ|,   R≥√(2s).

The mean of f over a full period depends on |h| and cannot increase on h≥1. The desired mean is therefore at most the maximum over h∈[0,1] of the average of f(√(2s)|h+cosθ|) over 0≤θ≤π. The squared prefactor r^(−2k)(1+r²)^n divided by binom(n,k) is the exact rational nⁿ/[kᵏ(n−k)^(n−k)binom(n,k)]. Both it and s are symmetric in k and n−k.

Run `node centered-esp-angular.js 21 169`. The 384 angle intervals and 192 offset intervals enclose the continuous maxima. The verifier rounds s down in quarter-unit bins and the argument of f down in units of 1/256. It computes upper values for f by a positive exponential Taylor lower sum and a squared-integer square-root test. Machin's identity, an alternating cosine expansion, and a 1-Lipschitz angle allowance enclose cosine at every boundary. The maxima of the bins are multiplied by the exact factorial prefactors. Orders k=0,n follow from e₀=1 and the product AM–GM inequality. The largest upper bound is 2.482198 at n=63,k=4. All readable source and raw outputs accompany this text.

For a centered real covariance B, Gaussian Cauchy–Schwarz with positive marginal covariance |B| bounds the normalized absolute degree-k permanent term by 2.482198 h_k(|B|), with h_k the complete homogeneous symmetric polynomial of its eigenvalues. Indeed, homogeneity gives |e_k(Z)|²≤C binom(n,k)(‖Z‖²/n)^k. A standard circular complex Gaussian gives E‖Z‖^(2k)=k! h_k(|B|), and the factor n^k/(n)_k cancels exactly. The same argument applies to complex cross covariances using a common positive marginal majorant. In both cases the constant applies through the actual matrix dimension. Beyond the dimension the exact degree terms vanish, so adding positive majorants remains harmless.
