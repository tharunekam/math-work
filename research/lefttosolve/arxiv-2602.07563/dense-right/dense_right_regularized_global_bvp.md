# A finite-dimensional shooting reduction for macroscopic physical tails

Fix a compact set of canonical complex contour fields \(v,\beta,T\), with \(\min |\beta|>0\), and a compact real scalar range \(z>0\). Put \(b=z\beta\). For a label law \(\mu\) of finite entropy with density \(p\), use survival \(A(r)=\int_r^1p\), \(X=(1+A)/2\), and age \(J'=b[X-(X-v)J], J(0)=1\). Define
\[
 S_\epsilon(p)=-\Re(zT)+\int p\log\!\left(|b|\sqrt{|J|^2+\epsilon^2}/p\right)
  -\tfrac12\int(\Re b)A(1-A),\qquad \epsilon>0 .
\]
This upper-bounds the physical entropy variational action, which allows \(\log 0=-\infty\). Work either with all probability laws, or with a prescribed mass in each of a fixed finite partition into intervals. Its maximum equals the largest action among the following stationary trajectories:
\[
\begin{aligned}
 p&=|b|\sqrt{|J|^2+\epsilon^2}\,e^{-1-a},&
 A'&=-p,& J'&=b[X-(X-v)J],\\
 a'&=\tfrac12\Re[b(1-2A)-Pb(1-J)],&
 P'&=b(X-v)P-\frac{p\overline J}{|J|^2+\epsilon^2}.
\end{aligned}
\]
The boundary conditions are \(A(0)=1,A(1)=0,J(0)=1,P(1)=0\). In a mass-constrained problem \(A\) also has its prescribed values at bin boundaries and \(a\) can jump there. Both \(J\) and its complex adjoint \(P\) are continuous. Empty bins use \(p=0\) on that interval, without an exponential multiplier. In the unconstrained case the shooting data consist of the three real components of \((a(0),P(0))\). Each additional nonempty bin after the first adds one real multiplier. This is a reduction for checking fixed-scale upper bounds; this note does not assert that the hard physical tail inequalities have already been verified.

**Existence and stationarity.** The action with the entropy removed is continuous in the weak measure topology for fixed \(\epsilon>0\). Weak convergence gives pointwise convergence of bounded survivals outside the countably many atoms of the limit and hence convergence in spatial \(L^1\). Variation of constants then gives uniform convergence of the ages. The truncated age modulus is jointly continuous, strictly positive and bounded. Weak lower semicontinuity of entropy and compactness yield a finite-entropy maximizer. For fixed bin masses, the mass constraints pass to any limit of a bounded-entropy maximizing sequence because its finite-entropy limit has no atoms at the cuts.

For an admissible density variation, \(\delta J'=-b(X-v)\delta J+b(1-J)\delta A/2\). Terminal integration using the displayed adjoint gives the continuous spatial first-variation function of the action with entropy removed:
\[
 K(r)=\log(|b(r)|\sqrt{|J(r)|^2+\epsilon^2})+
 \tfrac12\int_0^r\Re[Pb(1-J)-b(1-2A)].
\]
This follows by differentiation along convex interpolations of two probabilities. The lower bound supplied by \(\epsilon\) makes the first-order remainder uniform for a fixed segment. If the putative maximizer did not maximize \(\int K\,d\mu-D(\mu\|dr)\) under the same masses, interpolation toward its unique Gibbs maximizer would strictly increase the original action by convexity of entropy and the first-variation formula. Thus \(p\) is proportional to \(e^K\) in each nonempty bin. In particular it is bounded and positive there, and differentiating its normalization field gives the equation for \(a\). Conversely every shooting root with the stated nonnegative mass constraints represents an admissible law. The largest stationary value therefore equals the maximum; there is no presumption of uniqueness.

**Compact bounds for exhaustive tests.** Write \(M=\|b\|_\infty,m=\min|b|,V=|v|\). Grönwall gives \(|J|\le L=(1+M)e^{M(1+V)}\). The terminal equation and \(\int p=1\) give \(|P|\le e^{M(1+V)}/(2\epsilon)\). Consequently \(|a'|\le K_0=M[1+(1+L)e^{M(1+V)}/(2\epsilon)]/2\) inside each nonempty bin. On a bin of length \(d\) and mass \(q>0\), normalize with \(a_j=a\) at its initial endpoint. Then
\[
 \log(d m\epsilon/q)-K_0d\le 1+a_j\le
 \log(dM(L+\epsilon)/q)+K_0d .
\]
Use the bounded rescaled datum \(1+a_j+\log q\) as \(q\downarrow0\). In that coordinate the bin density contains an explicit factor \(q\), and extends to an empty bin by setting the density to zero. Using \(A'=-p\), the stationary action can also be computed as \(-\Re(zT)+\int p(1+a)-\tfrac12\int(\Re b)A(1-A)\).

**Recovering strict physical gaps.** On any compact set of parameters, scalars and allowed laws, the supremum of \(S_\epsilon\) decreases as \(\epsilon\downarrow0\) to the supremum of the original action. Indeed select maximizing measures along a decreasing sequence. Their entropy is uniformly bounded whenever their objective values stay above a finite comparison level. At a subsequential limit, apply upper semicontinuity at each fixed larger \(\epsilon\) and then decrease that larger cutoff to zero, using monotone convergence for the bounded-above logarithm. This works with prescribed bin masses and compact mass ranges, since the limit has no atoms at fixed cuts. Thus any true uniform strict macroscopic gap admits a positive regularization width; verification at that single width suffices.

For scalars near the true center, exclude far empirical survivals through finitely many single-bin observations. If the uniform CDF error exceeds \(\delta\), monotonicity implies that a mesh of width below \(\delta/4\) contains a point where the absolute CDF error exceeds \(\delta/2\). The observation with a positive discrepancy may use the right mesh endpoint and a negative discrepancy the left one. For each cut and each closed discrepant mass range, the preceding four-real-unknown problem bounds the entire corresponding variational contribution. Together with a local entropy gap such as dense_right_riccati_hessian.md and with the scalar extreme estimates, this gives a finite-dimensional route from compact pointwise comparisons to the complete physical saddle expansion.
