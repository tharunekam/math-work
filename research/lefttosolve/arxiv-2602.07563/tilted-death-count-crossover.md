# Poisson approximation of the true tilted death count up to the three-halves scale

Let $D$ denote the full number of deaths in the exponential matching queue, tilted by its exponential matching reward at a **real** normalized price $-1<u<1$. If $m\ge n\ge k$ and $\lambda=k^2/m\le A\sqrt{k}$ for fixed $A<\infty$, then uniformly over these boards and real prices
\[
 d_{\mathrm{TV}}(\mathcal L_u(D),\operatorname{Poisson}(\lambda r_k))\longrightarrow0 .
\]
This includes means growing proportionally to $\sqrt{k}$. Here $r_k=v_{k,1}$ is the exact finite-board normalized first death coefficient, and $\lambda r_k$ is the ratio of the one-death and zero-death probabilities under the actual tilt. The [earlier Poisson limit](rectangular-death-intensity.md) treated bounded $\lambda$.

Write $q_k=\frac{\lambda^2}{2k}(U_{k,2}-r_k^2)$ and $\mu_k=\lambda r_k$. The [Gaussian crossover proof](three-halves-gaussian-crossover.md) and its [uniform marked form](independent-review/GAUSSIAN_CROSSOVER_REVIEW.md) imply for every fixed finite $H$, even for complex prices $|u|<1$,
\[
 Z(h)e^{-\mu_k h}=\exp(q_k h^2)(1+o(1)),\qquad |h|\le H .
 \tag{1}
\]
Indeed $(1+\theta r_k h)^k=\exp(\lambda r_k h-\lambda^2r_k^2 h^2/(2k)+o(1))$ uniformly there, since $\theta=\lambda/k$, $|r_k|\le7$ and $k\theta^3=O_A(k^{-1/2})$. In the Gaussian exponent the remaining denominator $(1+\theta r_kh)^2$ can be replaced by 1 with error $o(1)$. All $q_k$ and the two-sided magnitudes of the bounded-mark correction exponentials are controlled in terms of $A,H$. These facts turn subsequential Gaussian convergence into the stated uniform relative error. For $k/n\to1$, $u\to v$ and $\lambda/\sqrt k\to L$, the saturated profile in the independent review gives $q_k\to-vL^2/[(2-v)^2(3-v)]$, including the independently treated endpoint $v=1$. At $v=0$ the correction vanishes at every limiting aspect ratio.

For real prices, $G(h)=Z(h)/Z(1)$ is the probability generating polynomial of $D$. Division in (1) therefore gives
\[
 G(h)e^{-\mu_k(h-1)}=\exp(q_k(h^2-1))(1+o(1)).
 \tag{2}
\]
Restricted to a fixed neighborhood of 1, the ratio of the two sides is nonzero and tends uniformly to 1. Taking its logarithm with value zero at 1 and applying the Cauchy estimates to two derivatives proves
\[
 \mathbb E_u D=\mu_k+2q_k+o(1),\qquad
 \operatorname{Var}_u D=\mu_k+4q_k+o(1).
\]
These are uniform absolute errors, including when $\mu_k$ grows.

To prove total variation convergence take any sequence of such instances. For bounded $\mu_k$, the $\lambda$ are bounded too: at real prices the first moment update is a convex combination of $r_{j-1}$ and $h_j\ge j/k$. Beyond $k/2$ the product of the contraction coefficients is bounded away from one by $A_{j,1}\le1-1/(3j)$, so $r_k$ has a uniform positive lower bound for large $k$. The earlier bounded-$\lambda$ Poisson theorem applies.

On a subsequence with $\mu_k\to\infty$, (2) on the unit circle gives a uniform $\epsilon_k\to0$ such that
\[
 |G(e^{it})-e^{\mu_k(e^{it}-1)}|
   \le C_A e^{\mu_k(\cos t-1)}(\epsilon_k+|t|),\qquad |t|\le\pi .
\]
Indeed $|e^{q_k(e^{2it}-1)}-1|\le C_A |t|$. Fourier inversion and $1-\cos t\ge 2t^2/\pi^2$ imply a uniform bound $C_A(\epsilon_k/\sqrt{\mu_k}+1/\mu_k)$ on the difference of any two corresponding point probabilities. There are $O(K\sqrt{\mu_k})$ integers within $K\sqrt{\mu_k}$ of $\mu_k$. Outside that range Chebyshev gives an $O(1/K^2)$ probability bound for each law from the preceding moment estimates. Send first $k\to\infty$ then $K\to\infty$. The subsequence criterion now proves the uniform assertion.
