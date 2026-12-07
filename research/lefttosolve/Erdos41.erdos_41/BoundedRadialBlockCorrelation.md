# A bounded nonlinear correlation forced between consecutive rank blocks

Fix $D\ge1$. Let $a_1<\cdots<a_N$ be integers of diameter at most $DN^3$. Write $F_N(\theta)=\sum_{i=1}^N e^{2\pi \mathrm i a_i\theta}$, $E_3=\int|F_N|^6$ and $T_3=6N^3-9N^2+4N$. Frequencies are sampled with uniform Lebesgue probability on the circle. Put
$$
 Z_N(t)=N^{-1/2} U\sum_{i\le\lfloor Nt\rfloor} e^{2\pi\mathrm i a_i\theta}, \qquad 0\le t\le1,
$$
where $U$ is an independent uniform unit complex number. All scalar statistics in the conclusion are rotation-invariant, so $U$ can be omitted when evaluating them.

Set $\lambda=1/(512D)$ and $f(z)=|z|^6e^{-\lambda|z|^2}$. Let $W$ be circular complex Brownian motion normalized by $\mathbb E|W(t)|^2=t$. Its backward heat extension has the explicit radial form
$$
 u(t,z)=\mathbb E f(z+W(1-t))=g_t(|z|^2),\qquad
 g_t(x)=(-\partial_\lambda)^3
 \frac{\exp[-\lambda x/(1+\lambda(1-t))]}{1+\lambda(1-t)}.
$$
In the derivative formula treat $\lambda$ as a variable before evaluating at $1/(512D)$.

**Finite theorem.** Some square dyadic $K$, $\eta>0$ and $N_0$ depend only on $D$. For every such row with $N\ge N_0$, either $E_3-T_3\ge\eta N^3$, or one of the consecutive macroscopic rank blocks $t_j=j/K$, $0\le j<K$, satisfies
$$
 \mathbb E\left[
    2g'_{t_j}(|Z_N(t_j)|^2)
      \operatorname{Re}\{\overline{Z_N(t_j)}
       (Z_N(t_{j+1})-Z_N(t_j))\}
 \right]\le -\frac{1}{40DK}.
$$
The prime here is the derivative in $x$. The predictor $2g'_t(|z|^2)z$ is bounded and smooth. It sees only the preceding partial sum. Even the increment may be clipped at a sufficiently large fixed radius depending only on $D,K$, at the cost of replacing 40 by 80. An ordinary B₃ row has $E_3=T_3$ exactly. The same forced correlation applies to a triangular array with $E_3-T_3=o(N^3)$, including every array with $o(N^2)$ primitive supports, by the padding identity in [LinearCollisionDensity.md](LinearCollisionDensity.md).

## An endpoint discrepancy on the circle

On the arc $|\theta|\le1/(6DN^3)$ rotate the sum by its middle frequency. Its real part is at least $(\sqrt3/2)N$, because all its phases then lie within $\pi/6$ of zero. Thus
$$
 \mathbb E f(Z_N(1))\le \frac{E_3}{N^3}
 -\frac{9}{64D}(1-e^{-3\lambda N/4}).
$$
The arc has length $1/(3DN^3)$. Its integrand loss from $|Z_N|^6$ is at least $(3N/4)^3(1-e^{-3\lambda N/4})$. On the other hand $|W(1)|^2$ has the mean-one exponential distribution, giving
$$
 u(0,0)=6(1+\lambda)^{-4}\ge6-24\lambda=6-3/(64D).
$$
Along any array with $E_3-T_3=o(N^3)$, this leaves an endpoint deficit of at least $3/(32D)$ in the limit. Convergence of raw balanced moments through order six for B₃ does not remove this deficit for a bounded smooth test.

## What lower-order orthogonality supplies

Consider any array with $E_3-T_3=o(N^3)$. The exact padded-pair identity gives $E_2-(2N^2-N)=o(N^2)$, where $E_2=\int|F_N|^4$. Its nontrivial pair equalities bound the error from every weighted mixed fourth moment with rank coefficients of magnitude at most one, after normalization by $N^2$. The equal-multiset terms are the same as for independent uniform unit phases on the individual ranks. For any fixed list of rank cutoffs these independent normalized partial sums have the circular Brownian mixed moments through degree four in the limit. Indeed disjoint increments have limiting squared norms equal to their respective interval lengths, distinct pairings give the Gaussian fourth moments, and repeated-index corrections are $O(1/N)$. Global rotation kills every unbalanced monomial. Second moments on the circle are exact.

On the countable dyadic grid, extract a common subsequence with convergence of all finite-dimensional laws by tightness of each coordinate and a diagonal argument. The full endpoint sixth bound also uniformly bounds the sixth moment of every partial sum: the integral of a sixth power counts nonnegative equal-sum terms and restriction drops terms. It follows by uniform integrability that joint moments through degree four pass to the limit. Write $Z(t)$ for the limiting dyadic variables. Their second and fourth mixed moments match those of the normalized Brownian path just described. In particular $\mathbb E|Z(t)-Z(s)|^4=2|t-s|^2$; they admit a continuous modification. The estimates below themselves use only dyadic evaluations. Expectations of bounded continuous predictors times a first-power increment also pass to the limit by the uniform second moment bound.

## A predictable sum of first-order increments

Identify $\mathbb C$ with $\mathbb R^2$. For $K$ a square power of two put $\Delta Z_j=Z(t_{j+1})-Z(t_j)$. Every process with the fourth-moment laws just obtained satisfies
$$
 \left|\,\mathbb E f(Z(1))-u(0,0)
  -\sum_{j<K}\mathbb E[\nabla u(t_j,Z(t_j))\cdot\Delta Z_j]\,\right|
 \le C_f K^{-1/4}.
$$
Here $C_f$ is independent of the process. The following argument avoids any assumption about conditional variances or a martingale law.

Taylor-expand $u(t_{j+1},Z(t_{j+1}))-u(t_j,Z(t_j))$ through second order in space and first order in time, and sum. Bounded derivatives of $f$ also bound the space derivatives of its heat extension. The heat equation controls its time and mixed derivatives. By the second and fourth increment moments, the summed expectations of the space remainders of size $O(|\Delta Z_j|^3)$ and the mixed time errors are $O_f(K^{-1/2})$.

For the second-order term the matrix $\Delta Z_j\Delta Z_j^\top$ should average to $I/(2K)$ at the required precision. It need not do so conditionally at each individual step. Split the fine grid into $\sqrt K$ coarse blocks of length $h=K^{-1/2}$. Freeze the Hessian $D^2u$ at the start of each coarse block. Its change inside the block has $L^2$ norm $O_f(\sqrt h)$ using the second increment moment and the Lipschitz bounds. The matrix $\Delta Z_j\Delta Z_j^\top-I/(2K)$ has $L^2$ norm $O(1/K)$. Thus unfreezing the weights costs $O_f(\sqrt h)$ in the full sum. For a whole coarse block the sum of the centered matrices has $L^2$ norm $O(\sqrt{h/K})$: its squared norm uses only joint fourth moments and therefore equals that for independent Brownian increments on that block. Multiplication by the bounded frozen Hessian and summation over $1/h$ blocks cost $O_f((Kh)^{-1/2})$. Both errors are $O_f(K^{-1/4})$. After this substitution the space term cancels the time term by $\partial_tu+\tfrac14\Delta u=0$. Telescoping proves the estimate.

Choose a square dyadic $K$ with $C_f K^{-1/4}<1/(40D)$. If the finite theorem failed at this $K$, there would be arbitrarily long rows with $(E_3-T_3)/N^3\to0$ and every displayed block expectation greater than $-1/(40DK)$. Passing to a dyadic limit would give a predictable sum at least $-1/(40D)$. The deficit and Taylor estimate give an upper bound $-3/(32D)+1/(40D)<-1/(40D)$, a contradiction. Radial differentiation yields the stated scalar test. To clip an increment at radius $R$, the expectation changes by at most $\|\nabla u\|_\infty \mathbb E|\Delta Z_j|^2/R$. Here $\mathbb E|\Delta Z_j|^2\le 1/K+1/N$, so a fixed sufficiently large $R$ gives the final assertion.

## Exact finite character checks

For an ordinary B₃ row of diameter $L$, choose $q=3L+1$ and evaluate at the $q$-th roots of unity. Balanced equalities through order six then do not wrap. Away from the principal character the exact normalized sixth moment is
$$
 \frac{qT_3-N^6}{(q-1)N^3}.
$$
For an early block $P$ of size $m$ and disjoint later block $Q$ of size $d$, the nonprincipal average of $\operatorname{Re}(F_Q\overline{F_P})|F_P|^4/N^3$ is exactly $-dm^5/((q-1)N^3)$. On the full grid the B₃ condition forbids all of these equalities, and the omitted principal character contributes $dm^5$. These identities use the untruncated statistic. The bounded predictor theorem above instead applies with a single continuous sampling law across all ranks. The [finite check](verify_radial_block_statistics.js) sums the nonprincipal characters directly and compares them with the two exact rational expressions.

For the original problem, the new condition that could rule out a fixed budget is cancellation for these explicit bounded radial tests along some sequence of lengths. The proof gives a necessary cross-scale correlation for any proposed counterexample. It does not prove that such correlation is impossible in an infinite row.
