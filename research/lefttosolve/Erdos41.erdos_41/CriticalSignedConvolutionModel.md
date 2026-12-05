# A discretely self-similar critical measure with bounded signed triple convolution

There exists a nonzero singular locally finite Borel measure μ on [0,∞) with all of the following properties:
\[
 \mu([0,X])\asymp X^{1/3}\quad(X>0),\qquad
 \mu(4096E)=16\mu(E)
\]
for every Borel E, and both μ*μ*μ and μ*μ*μ̃ have globally bounded Lebesgue densities (μ̃ is reflection). A positive constant multiple may be chosen to satisfy the true-B₃ continuum bounds μ*μ*μ≤6 dx and μ*μ*μ̃≤2 dx simultaneously. Its support away from zero contains no b,c,e>0 with b=c+e. Thus a proof of Erdős 41 cannot follow solely from critical two-sided growth, the usual positive and signed continuum packing inequalities, and recurrence of the normalized profile under dilations. The construction supplies an actual real measure. It does not give an integer B₃ sequence.

## A Fourier-decaying shell with gaps in its difference set

Write L=4096. In every surviving interval of the L-adic subdivision choose an independent uniform residue r from 0,…,7, and retain exactly the 512 children with indices r+8t, 0≤t<512. Give children equal masses. Every candidate child is retained with probability 1/8 and the choices of child *sets* at different parents are independent. The conditions of [Shmerkin, Salem sets with no arithmetic progressions, Theorem 2.1](https://arxiv.org/pdf/1510.07596) hold with constant branching parameters M=L and retained count 512. The dimension ratio is log(512)/log(4096)=3/4. Fix a realization for which the limiting probability ρ obeys
\[
              |\widehat\rho(k)|\le C(1+|k|)^{-\gamma}
              \quad (k\in\mathbb Z),\qquad \gamma=17/48<3/8 .
\]
The exponent in that theorem is half the parameter σ, here 2γ=17/24<3/4. The measure has no atoms because every level-j interval has mass 512^(−j). Choose a nonnegative smooth cutoff supported strictly inside (0,1) of positive ρ-integral. After multiplying by this cutoff, normalizing, and translating by 2, call the new probability ν. Its Fourier estimate holds for real frequencies as well: write ξ=k+θ with k integral and |θ|≤1. The cutoff times exp(−2πiθx) is smooth periodic with all derivative bounds uniform in θ, so convolution with its rapidly decreasing Fourier coefficients transports the integer bound to k+θ. Translation only introduces a phase.

Let K=supp ν⊆[2,3]. Distinct points of the original Cantor set first occur in different children at some digit m≥1. Those child indices differ by at least 8 and at most 4088, and all later digits contribute a total difference in [−1,1] in units of that child. Consequently each positive difference in K−K belongs to
\[
              \bigcup_{m\ge1} [7,4089]L^{-m}.
\]
This holds for closed children as well, which are separated at their first split. For every q≥0 any such difference either is smaller than L^(−q) or is at least 7L^(−q). The difference set therefore stays at distance at least L^(−q) from [2,3]L^(−q), including zero and negative differences.

## Summing the real dilates

Let r_j=L^j for all integers j, D_r(x)=rx, and
\[
       \mu_j=r_j^{1/3}(D_{r_j})_*\nu,\qquad \mu=\sum_{j\in\mathbb Z}\mu_j.
\]
The supports are in [2r_j,3r_j]. The geometric series gives local finiteness, μ([0,X]) comparable to X^(1/3) with positive uniform constants, and the exact dilation identity. Its support is singular: at level m, the original 512^m intervals have combined length (1/8)^m, and dilation and countable union preserve null sets.

For any three sites in shells with scales r_j≥r_k≥r_l, the absolute value of either an all-positive triple sum or a signed sum with one opposite sign lies between r_l and 9r_j. Only cancellation between the two largest equally scaled, oppositely signed sites requires attention. If their scale is r_j and the small site has scale r_l, use the difference-set separation with q=j−l and then multiply by r_j. Equal large sites give difference zero and also satisfy the bound. If the largest scale is unique, it dominates the other two since 2−6/L>1. If two largest scales have the same sign, their combined magnitude is at least 4r_j versus at most 3r_j from the other site. If all scales coincide, the same comparison applies.

Each individual convolution of three shells, in either sign pattern, has a bounded continuous density. With j≥k≥l, Fourier inversion and the decay above give
\[
 \begin{aligned}
 \|f_{jkl}\|_\infty
 &\le C(r_jr_kr_l)^{1/3}(r_jr_k)^{-\gamma}
             \int_{\mathbb R}|\xi|^{-2\gamma}
                        (1+r_l|\xi|)^{-\gamma}\,d\xi\\
 &\le C_\gamma (r_jr_k/r_l^2)^{-(\gamma-1/3)} .
 \end{aligned}
\]
The integral after rescaling is finite: 2γ<1 at zero and 3γ>1 at infinity. Reflection leaves the Fourier modulus unchanged. This estimate decays in the differences of shell indices and is invariant under their simultaneous shift.

For every s≠0 fix index offsets m=j−l and n=k−l with 0≤n≤m. The support inequalities force r_l≤|s|≤9r_{l+m}, so there are at most m+2 placements of l since L>9. Each contributes at most Cγ L^(−(γ−1/3)(m+n)). The sum over m,n, including at most six permutations, is uniformly finite. Each shell convolution has zero mass at 0, and a countable sum of such measures still has none. By monotone summation of their nonnegative densities, the full convolutions have the asserted bounded densities. Multiplying μ by a sufficiently small positive scalar gives both specified numeric caps.

Finally the dilation-normalized family μ_t(E)=exp(−t/3)μ(exp(t)E) is periodic of period log 4096. Choosing t uniformly on one period gives a stationary law under real logarithmic dilation. Every realization still has the same two-sided cubic-root growth and convolution controls, so passing to a stationary dilation law does not eliminate this example.
