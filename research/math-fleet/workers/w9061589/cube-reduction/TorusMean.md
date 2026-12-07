# A mean-plus-Hessian estimate on the unit torus

For a smooth 1-periodic field $w:\mathbb R^3\to\mathbb R^3$, the cube estimate implies

$$\|w\|_\infty\le\left\|\int_Q w\right\|+\left(15+\tfrac{3\sqrt3}{4}+\tfrac3{16}\right)\|D^2w\|_{L^{5/3}(Q)},\qquad Q=[0,1]^3.$$

Let $E_jf(x)=\int_{-1/2}^{1/2}f(x+h e_j)\,dh$. These coordinate averaging operators commute and contract $L^1$. The fundamental theorem of calculus, translation invariance of the torus and the triangle inequality give

$$\|f-E_jf\|_1\le\int_{-1/2}^{1/2}\|f(\cdot+h e_j)-f(\cdot)\|_1\,dh\le\left(\int_{-1/2}^{1/2}|h|\,dh\right)\|\partial_j f\|_1=\tfrac14\|\partial_j f\|_1.$$

Periodicity gives $E_j(\partial_j w)=0$. Since the Euclidean operator norm of a matrix is bounded by the sum of its column norms and $\|\partial_{jj}w(x)\|\le\|D^2 w(x)\|$, it follows that $\|Dw\|_1\le\sum_j\|\partial_j w\|_1\le(3/4)\|D^2w\|_1$. Next, telescope $I-E_1E_2E_3=(I-E_1)+E_1(I-E_2)+E_1E_2(I-E_3)$ to obtain $\|w-\int_Qw\|_1\le (1/4)\sum_j\|\partial_j w\|_1\le(3/16)\|D^2w\|_1$. The desired factor follows by substitution into the cube inequality and $\|D^2w\|_1\le\|D^2w\|_{5/3}$ on a set of volume one.

For a smooth periodic solution of the unforced incompressible Navier–Stokes equations, integration over one cell shows that its mean velocity is constant. The Laplacian and pressure gradient integrate to zero. The convective term equals the divergence of $v\otimes v$ since $\nabla\cdot v=0$, and its spatial integral also vanishes. Thus a uniform $L^{5/3}$ bound on the velocity Hessian alone is sufficient for a uniform pointwise velocity bound. Proving that Hessian estimate remains an independent PDE problem. This corollary is a mathematical derivation, separate from the kernel-checked two-hypothesis reduction.
