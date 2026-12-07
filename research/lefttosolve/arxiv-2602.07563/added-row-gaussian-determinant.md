# A positive rank-one determinant for the joint threshold and randomized matching cost

Retain \(T,C\) from the [added-row threshold identity](added-row-beta-gram.md) on a \(k\)-by-\(n\) base board. Thus \(C\) is the physical size-\(k\) cost, \(T=\sum_j(C-c_j)\), and \(T/n\le C\le kT/n\). Let \(X_i\ge0\) be the integrated population in stage \(i\) of the original death queue with row dimension \(n\), with the stage reward unweighted. Its physical cost representation, applied **after transposition**, states for integer \(a\ge0\) that
\[
 C_{k,k+a,n}\stackrel d=\sum_{i=1}^k\frac{X_i}{a+i}.
\]
The entire vector \(X\) is sampled once from a queue independent of \(a\). Its finite moments of every order follow from the finite exponential trajectory representation. Set \(D=\operatorname{diag}(1,\ldots,k)\), \(v=(\sqrt{X_1},\ldots,\sqrt{X_k})^T\).

Choose independent circular complex Gaussians \(G_i\) of variance \(1/i\), independent of \(X\). Here a variance-\(\sigma^2\) complex Gaussian has density \(e^{-|g|^2/\sigma^2}/(\pi\sigma^2)\) on the complex plane. If \(E_0\) is a fresh standard exponential independent of \((T,C)\), then
\[
 \boxed{(T,E_0C)\stackrel d=
 \left(\sum_i|G_i|^2,\left|\sum_i \sqrt{X_i}G_i\right|^2\right).} \tag{1}
\]
In particular, for real \(a,\tau\ge0\),
\[
 \boxed{\mathbb E e^{-aT-\tau E_0C}=
       k!\,\mathbb E_X\left[\det(aI+D+\tau vv^*)^{-1}\right].} \tag{2}
\]
The matrices inside (2) are positive definite for these real parameters. This is an exact determinant on all ranks and all row-surplus layers, for the exponentially randomized cost.

**Proof.** Initially take \(a\) a nonnegative integer and \(\tau\ge0\). Inserting \(e^{-a\sum|G_i|^2}\) multiplies the Gaussian mass by \(M_a=\prod_i i/(a+i)\) and changes the independent variances to \(1/(a+i)\). Conditionally on \(X\) the linear form is then a circular Gaussian of variance \(v^*(aI+D)^{-1}v\), so its squared modulus is this variance times a fresh standard exponential. Thus the right side of (1) has joint Laplace value \(M_a\mathbb E_X[1/(1+\tau\sum X_i/(a+i))]\). The added-row identity for the bounded test \(c\mapsto(1+\tau c)^{-1}\) gives exactly the same transform for \((T,E_0 C)\). For fixed \(\tau\), the integer moments determine the weighted finite measure in \(e^{-T}\in[0,1]\). Uniqueness of the nonnegative Laplace transform in the other coordinate gives (1). Now any real \(a\ge0\) is allowed. Applying the rank-one determinant lemma to the Gaussian evaluation proves (2).

**Conditional Gram moments for the physical cost itself.** Let \(\xi\) be uniform on the complex unit sphere and independent of \(X\); put \(q(\xi)=\sum_i i|\xi_i|^2\). For \(t>0\) and every nonnegative integer \(h\), a continuous version of the conditional moment is
\[
 \mathbb E[(C/T)^h\mid T=t]
 =\frac{\mathbb E_{\xi,X}\!\left[e^{-tq(\xi)}
      \left|\sum_i\sqrt{X_i}\xi_i\right|^{2h}\right]}
 {h!\,\mathbb E_\xi e^{-tq(\xi)}}. \tag{3}
\]
Radial disintegration in the Gaussian integral yields the tilted sphere measure. The independent multiplier \(E_0\) contributes \(h!\), which is essential. Continuity follows by dominated convergence on compact \(t\)-intervals. Since \(C/T\in[1/n,k/n]\), these moments determine the conditional law and its entire conditional exponential transform. In particular the right side of (3) satisfies the corresponding compact moment inequalities despite the unbounded queue occupations inside its integral.

At \(t\downarrow0\), unitary invariance yields the limit
\[
 \lim_{t\downarrow0}\mathbb E[(C/T)^h\mid T=t]
 =\frac{\mathbb E(\sum_i X_i)^h}{k(k+1)\cdots(k+h-1)} .
\]
Indeed \(|\xi_1|^2\) has the beta \((1,k-1)\) law for \(k>1\); at \(k=1\) it equals one. The unweighted prefix identity for the death queue gives
\(\sum_i X_i\stackrel d=\sum_{j=1}^k\gamma_jY_j\), with independent standard exponentials \(Y_j\) and \(\gamma_j=j/(n-k+j)\). For completeness, this prefix identity also follows by sending the column dimension \(a+k\) to infinity in the original matching representation: the cost scaled by \(a\) tends to \(\sum_i X_i\) in this orientation. In the opposite orientation with row dimension \(a+k\), finite horizons have rates \(a+k-i\), and the probability of any death before the last horizon tends to zero by the union bound over the \(k\) stages, each with probability at most \(k/(a+k-i+k)\). Conditional on that no-death path, the independent physical holding scales after multiplication by \(a\) tend to \(\gamma_i\). Hence the stated limit law holds by bounded-test convergence for fixed \(k,n\). Decomposing \(Y_j\) into their gamma sum and their independent Dirichlet proportions now shows
\[
 (C/T\mid T=t)\ \Longrightarrow\ 
 \sum_{j=1}^k\gamma_j B_j\quad(t\downarrow0),\qquad
 (B_1,\ldots,B_k)\sim\operatorname{Dirichlet}(1,\ldots,1).
\]
Moment convergence determines this limit on the common compact interval. At \(t\to\infty\), (7) of the added-row note gives \(\mathbb E[C/T\mid T=t]\to 1/n\); the deterministic lower bound \(C/T\ge 1/n\) then gives conditional convergence in every finite \(L^p\) to \(1/n\).

**Two-variable nonvanishing after exponential randomization.** For \(\Im a,\Im\tau>0\) use the right side of (2) by analytic continuation. Every \(q_a=v^*(aI+D)^{-1}v\) has strictly negative imaginary part almost surely, and \(1/\tau\) has strictly negative imaginary part. Thus
\[
 \frac{\tau}{M_a}\,\mathbb E e^{-aT-\tau E_0C}
   =\mathbb E_X\left[(1/\tau+q_a)^{-1}\right]
\]
on the continuation has strictly positive imaginary part. This formula is holomorphic there by the lower bound \(|\Im(1/\tau)|\) on the resolvent denominators on compact parameter sets. It agrees with the probabilistic integral wherever both expressions are defined in the right half-planes. In particular this randomized two-variable transform is nonzero on the product of upper half-planes. The operation on the cost is a genuine independent exponential randomization. Recovering the required zero-free disk for the original \(C\) would require a quantitative result on removing it. Positivity of (2) or of the individual moments (3) does not supply that result.
