# Two auxiliary invariants

The notation is as in `radical-leaf-transport.md`.

For any differentiable branch of normalized tensor eigenvectors, $e\cdot e=1$ and $C_t(e,e)=\lambda e$ with $\lambda\ne0$, the shape equation gives $\lambda^2 e\cdot M_te=0$. Norm transport then gives $\lambda A(e,e,e)=0$. Differentiating $\lambda=C_t(e,e,e)$ yields $\lambda'=A(e,e,e)+3\lambda e\cdot e'=0$. This remains valid for complex branches with bilinear normalization and the complexified polynomial identities. The compact real maximizer argument is stronger than just branchwise constancy, because it allows multiple maximizing eigenvectors. For other real branches one must account for degeneration or termination, and the complex bilinear unit quadric is not compact. The branch calculation alone gives no general inference about support rank in a limit.

Suppose a candidate nonzero shape has semisimple zero space $N$ and invertible complementary space $E$ with nonreal spectrum; let $P_N$ project onto $N$ along $E$. Then $G_t-P_N=O(t^{-2})$ and

$$\int_{-\infty}^{\infty}(G_t-P_N)\,dt=0.$$

Indeed $G_t$ is the derivative of $t(I-tM_0)^{-1}$, and $t(I-tM_0)^{-1}-tP_N$ tends to the same map on both rays: zero on $N$ and $-(M_0|_E)^{-1}$ on $E$. If $e\in N$ satisfies $C_0(e,e)=0$, the transported square and trace invariant give $\|L_e(0) G_t\|_{HS}=\|L_e(0)P_N\|_{HS}$ for every $t$. Integrating the squared difference and using the zero integral above gives

$$\int_{-\infty}^{\infty}\|L_e(0)(G_t-P_N)\|_{HS}^2\,dt=0.$$

Hence $L_e(0)(I-P_N)=0$ at $t=0$, i.e. $C_0(e,E)=0$. The same applies with any translated initial time. This removes the coupling of the invertible sector to vector-null directions in $N$, without assuming the spectral splitting orthogonal. It does not assert that these null directions span $N$.
