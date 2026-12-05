# Conditioning the real label masses in a physical saddle bound

Fix a subdivision of the ordered unit label interval into a finite number of bins. Let the mass of bin \(I_j\) be \(q_j\), and choose any positive reference density \(p\) of these same bin masses, differentiable inside each bin. Empty bins can be deleted. This comparison applies to the finite ordered physical age integral, as well as to its limiting real entropy variational problem.

Let \(F_j(r)=q_j^{-1}\int_{\inf I_j}^r p\), \(A(r)=\int_r^1 p\), \(X=(1+A)/2\), and
\[
 W(r)=q_j^2F_j(r)(1-F_j(r))/p(r),\qquad r\in I_j .
\]
For any law \(\mu\) of the same masses, set \(e=A_\mu-A\) and \(\xi^2=\int e^2/W\). The conditional KL decomposition and the sharp uniform Anderson–Darling entropy bound give \(D(\mu\|p\,dr)\ge\xi^2\). Indeed the within-bin survival difference is \(e/q_j\) in the conditional quantile coordinate \(F_j\), and the sum of the conditional relative entropies with weights \(q_j\) is exactly the full relative entropy. The change of variables yields the displayed weight. One also has the deterministic pointwise range \(-q_j(1-F_j)\le e\le q_j F_j\).

Use the reference age \(J'=b[X-(X-v)J]\) at scalar \(z\), where \(b=z\beta\); suppose \(J\ne0\). With \(l=bX/J\), \(g=b(1/J-1)/2\), use \(\rho=\Re l\) and
\[
 \sigma=\rho+\tfrac12\min\{-q_j(1-F_j)\Re b, q_jF_j\Re b\}.
\]
Use the zero-initial Volterra equations of dense_right_age_anderson.md with weight \(W\) in place of \(r(1-r)\), and denote their solutions by \(L,B,D\). Define
\[
 C=\tfrac12\sup W[\Re(b/J)]_+
   +\sqrt{\int W|l|^2 L}
   +\sum_j q_j\sup_{I_j}(\sqrt D+B/2),\qquad
 M^2=\sum_j\int_{I_j} W|\psi'|^2 ,
\]
where \(H_p\), the real first-variation field \(\psi\), and the backward adjoint \(Z\) are as in dense_right_entropy_envelope.md. In each bin
\[
 \psi'=(\log(|\beta|/p))'+\Re\{b[X/J-(X-v)]+b(1-J)Z/2\}
                 -(\Re b)(1-2A)/2 .
\]
The field may jump at bin boundaries. The empirical discrepancy vanishes at each boundary for laws without boundary atoms. Other laws of finite relative entropy have no boundary atoms, and the finite empirical experiment has no boundary atoms almost surely. Integrating by parts bin by bin thus has no jump term. Bounding the remaining age error bin by bin gives its stated mass-weighted supremum. Consequently
\[
 B_v(z,\mu)-D(\mu\|dr)\le H_p-D(\mu\|p\,dr)+M\xi+C\xi^2
 \le H_p+\frac{M^2}{4(1-C)}\quad(C<1).
\]
Here the first inequality uses the conditional measure change in defining \(\psi\), exactly as in the unconditioned comparison.

For a direct finite-rank bound at fixed counts \(kq_j\), replace the original uniform conditional samples in bin j by samples of density \(p/q_j\). Multiplying the multinomial probability by this change of measure introduces \(k!\prod_j (q_j^{kq_j}/(kq_j)!)\le1\) and the factor \(\exp[-k\int\log p\,d\mu_k]\). The remaining product has the just-derived deterministic modulus bound \(\exp(k[H_p+M\xi+C\xi^2])\). Moreover \(k\xi^2\) is exactly the sum of the independent Anderson–Darling statistics at sample sizes \(kq_j\) in nonempty bins. For each \(c<1\), its exponential moment is uniformly bounded by a constant depending only on \(c\) and the number of bins. In particular whenever the last displayed upper bound is strictly below the saddle and \(C<1\) with uniform slack, choose \(c<1\) close enough to one, and complete the square with denominator \(4(c-C)\). Summing the resulting exponentially separated estimates over the polynomial number of count vectors preserves strict exponential separation. Different continuous scalar-shell estimates may of course use different partitions. The common-center limiting Hessian is needed only on a scalar neighborhood containing the true saddle, not for this conditional tail comparison.

For constant within-bin density \(p=q_j/|I_j|\), \(F_j\) is the fixed linear cell fraction and \(W=q_j|I_j|F_j(1-F_j)\). All ingredients extend to zero mass continuously, including the entropy with \(0\log0=0\).
