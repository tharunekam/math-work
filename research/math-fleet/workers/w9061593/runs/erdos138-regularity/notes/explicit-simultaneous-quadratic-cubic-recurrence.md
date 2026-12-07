# Simultaneous short square and cube recurrence polynomial in the list dimension

Let d,Q≥1 be integers and α₁,…,α_d arbitrary real numbers. For s=2 or 3 there is an integer n≥1 such that max_i ‖n^s α_i‖≤1/Q (distance to a nearest integer) and

  n ≤ [2^20(d+1)(Q+1)]^[128 d(d+1)]       for s=2,
  n ≤ [2^20(d+1)(Q+1)]^[4096 d(d+1)]      for s=3.

This explicit coarse version of Schmidt's lattice method replaces the exponential-in-d exponent from sequential scalar synchronization. Its accuracy is for a genuinely short integer n, so it applies after reindexing onto a local Freiman progression, where the complete-prime Taylor counting argument cannot be used. The proof follows the Gaussian lattice alternative in Green–Tao and Lyall–Magyar, with rational inverse estimates worked out at 0f76f921. The native components and exact integer replays below are not a full Lean implementation of the lattice theorem.

Set T=[2^20(d+1)(Q+1)]^4, D=T^(2d), initial lattice Λ₀=Tℤ^d and u₀=Tα in ℝ^d. Use the integer horizons N₀=D^[16(d+1)] for squares and N₀=D^[512(d+1)] for cubes. All lower-dimensional Λ are intersections of the preceding lattice with a hyperplane in its real span, hence integral sublattices of Tℤ^d in the original Euclidean space. Write Δ for their Euclidean covolume. It is ≥1 since the squared Gram determinant of an integral basis is a positive integer, also in rank zero by convention. We maintain Δ≤D.

At rank r>0 consider Θ(x)=Δ Σ_{m∈Λ} exp(−π|x−m|²) on its span. Gaussian Poisson summation gives the dual series with coefficients exp(−π|ξ|²), ξ∈Λ*. Their total ≤2^d Δ by evaluating at zero and bounding the primal sum by the product sum on ℤ^d. Likewise Σ_{ξ}exp(−π|ξ|²/2)≤4^d Δ, using the rescaled Gaussian transform. These estimates hold also when the span is a proper subspace of ℝ^d. On a translate, Σ_{m∈Λ}exp(−π|x−m|²/2)≤4^d by the full shifted integer lattice sum in the original coordinates. The contribution of dual vectors |ξ|>√T is at most exp(−πT/2)4^d D<1/16. The same bound applies to Θ(x) if its distance from Λ exceeds √T. The inequalities follow directly from D=T^(2d) and T≫d log T, for instance T≥16d log T+16d+16 with the displayed T.

Average Θ(n^s u) on 1≤n≤N for the current real vector u. If its mean is ≥1/2, some n has distance ≤√T to Λ and the descent stops successfully. Otherwise the constant Fourier coefficient one and the tail bound imply that a nonzero dual ξ with |ξ|≤√T satisfies

  |E_{n≤N} exp(2πi n^s ξ·u)| ≥ δ = 1/(8·2^d D).

Indeed if every such mean had modulus below δ, their weighted sum would have absolute value at most 1/8. Write ξ=hγ with γ primitive in the dual. There is a v∈Λ with γ·v=1. The lower lattice Λ′=Λ∩γ^⊥ has covolume Δ′=|γ|Δ: append v to a basis of Λ′, whose transverse height is 1/|γ|. Thus |γ|≥1/D and h≤√T D. At the same time Δ′≤√T Δ. Starting at T^d and descending at most d times maintains Δ≤T^(3d/2)≤D.

For the square apply 0f76f921 to θ=ξ·u. Since δ^−1≤D² and 1+log(2N₀)≤D, after multiplying its denominator by h it supplies 1≤q≤D⁷ and an integer m with |qγ·u−m|≤D⁷/N². All square horizons in the descent are at least D^16, more than sufficient for this estimate. For the cube, 2^12/δ≤D³. The cubic bound at the same source yields q≤D^35 after the primitive multiplication, and |qγ·u−m|≤D^64/N³. All cubic horizons are at least D^512, hence satisfy the required D^300(1+log(2N))² bound. The primitive multiplier h changes the denominator, not the residual.

Project u_raw=q^s u−q^(s−1)m v orthogonally onto the span of Λ′, calling the projection u′. Its removed length is exactly q^(s−1)|qγ·u−m|/|γ|. In the square case set N′=floor(N/D^10); for n′≤N′ the rescaled removed length is at most (N′/N)² D^15≤1. In the cube case use N′=floor(N/D^64); the analogous bound is (N′/N)³ D^135≤1. In either case qN′≤N. Each floor costs at most an extra factor D in the lower bound on the next horizon. After j≤d descents the current N is at least D^[16(d+1)−11j] or D^[512(d+1)−65j], respectively, proving the earlier horizon assertions. Rank zero is an automatic success with n′=1.

When lifting a solution, choose n=q n′. The subtracted q^(s−1)m(n′)^s v belongs to the preceding lattice, and the lifted approximation incurs at most one unit of Euclidean error at each stage. Thus at the top the distance of n^s Tα to Tℤ^d is at most √T+d≤T/Q. Division by T gives the stated simultaneous recurrence with the explicit N₀ bounds.

The independent exact replay verifies 210 genuine integer lattice descent steps in dimensions up to six for both degrees. It constructs primitive complements by integral changes of basis, verifies Δ′²=|γ|²Δ² from exact Gram determinants, and checks the full denominator-lift and orthogonal projection identities in rational arithmetic. On two small prime-denominator models it finds 224 simultaneous nonzero-error recurrence witnesses in dimensions up to seven, with largest first witness 210. Such examples check the mechanism, not the all-real analytic estimates.

Reference for the lattice method and Gaussian alternative: N. Lyall and Á. Magyar, Optimal Polynomial Recurrence, appendix B, especially equations (37)–(39) and Lemma B.5, https://arxiv.org/pdf/1009.0766 . For the square specialization see the Green–Tao Proposition A.2 cited there. The absolute constants above are independently budgeted, not quoted numerical values from the papers.
