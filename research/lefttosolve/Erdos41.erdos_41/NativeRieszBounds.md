# Uniform Riesz bounds under measures with native difference spectrum

Let \(A\subset\mathbb Z\) be an ordinary \(B_3\) set. Let \(\nu\) be any positive probability measure on \(\mathbb T\) satisfying \(\widehat\nu(t)=0\) for \(t\notin A-A\), with \(\widehat\nu(t)=\int e(-t\theta)d\nu(\theta)\). For every finitely supported complex vector on \(A\),
\[
 \frac15\sum_a|c_a|^2\ \le\ \int\Big|\sum_a c_a e(a\theta)\Big|^2\,d\nu(\theta)\
 \le (2+\sqrt2)\sum_a|c_a|^2. \tag{1}
\]
These constants do not depend on \(A\), the finite support, or the probability measure. The lower bound concerns destructive interference between arbitrary complex modes. The proof uses positive definiteness of the measure and the full ordinary triple uniqueness in the ambient row. It places no absolute-continuity assumption on the measure.

Write \(z_a=e(a\theta)\) and index the finite covariance matrix by \(G_{ab}=\int\bar z_a z_b\,d\nu=\widehat\nu(a-b)\). Thus the sampled energy of \(f=\sum c_a z_a\) is \(c^* Gc\). The matrix is positive semidefinite, with every diagonal entry one.

**Exact fourth and squared-mode moments.** Take a unit vector \(c\) and put \(m=\sum_a|c_a|^4\), \(g=\sum_a c_a^2 z_a^2\), \(w=(G-I)c\). Then
\[
\begin{split}
 \int|f|^4\,d\nu &= 2-m+4 c^*w-4\operatorname{Re}\sum_a |c_a|^2\bar c_a w_a,\\
 \int f^2\bar g\,d\nu &=m+2\sum_a |c_a|^2\bar c_a w_a,\qquad
 \int|g|^2\,d\nu=m. \tag{2}
\end{split}
\]
To check the first line, expand \(z_a z_b\bar z_c\bar z_d\). A nonzero expectation requires \(a+b-c-d\in A-A\). Cross-adding such a representation gives equal triples, so either \(\{a,b\}=\{c,d\}\) as multisets, or the two pairs share exactly one term and differ by the unique native ordered pair following its cancellation. The equal multisets supply \(2-m\). For fixed nonzero residual \(u-v\), the summed coefficient before integration is \(c_u\bar c_v[4-2|c_u|^2-2|c_v|^2]\). The factors account for a repeated summand when the shared term equals \(u\) or \(v\). Summing against \(G_{vu}\) gives the displayed real expression. In the second line, a contributing positive pair against \((a,a)\) must contain \(a\), giving the stated ordered factor two off the diagonal. Distinct doubled characters are orthogonal under \(\nu\), since \(2a-2b\) for \(a\ne b\) is outside \(A-A\) by the same cross-adding argument. These deductions include realizations of native differences using any part of \(A\).

For a unit eigenvector \(Gc=\lambda c\), (2) becomes
\[
 \int|f|^4=4\lambda-2-(4\lambda-3)m,\qquad
 \int f^2\bar g=(2\lambda-1)m .
\]
If \(\lambda\ge3/4\), Jensen's inequality gives \(\lambda^2\le4\lambda-2\); smaller eigenvalues already satisfy the desired upper bound. Hence \(\lambda\le 2+\sqrt2<7/2\).

Cauchy–Schwarz against \(g\) gives
\[
 4\lambda-2\ge (4\lambda^2-2)m. \tag{3}
\]
If \(0\le\lambda\le1/5\), this implies \(m\ge(1-2\lambda)/(1-2\lambda^2)\ge15/23\). The last comparison reduces to \((1-5\lambda)(8-6\lambda)\ge0\). On the other hand, spectral decomposition gives \(G\preceq (7/2) I-(7/2-\lambda)cc^*\). The unit diagonal forces \(\alpha=\max_a|c_a|^2\le (5/2)/(7/2-\lambda)\le25/33\). If \(\alpha\le1/2\) then \(m\le1/2\). Otherwise \(m\le\alpha^2+(1-\alpha)^2\le689/1089<15/23\). This contradiction excludes every such eigenvalue and proves (1). Completion gives the corresponding two-sided estimate on \(\ell^2(A)\).

**Upper limit on a possible universal lower constant.** For each \(K\) there is a finite \(B_3\) set with every odd positive difference up to \(2K-1\). Take disjoint pairs \(\{B^j,B^j+(2j-1)\}\) for \(1\le j\le K\), with \(B>10K+3\). In an equal triple the low digits agree and the high powers match pair multiplicities. After cancellation the differing choices of endpoints would yield a signed sum of at most three positive odd labels equal to zero. Parity excludes one or three terms; two cancelling terms must use the same label, hence the same pair, and cancel also as endpoints. Thus this is an ordinary \(B_3\) set. The probability with density \(2\,1_{\{\cos(2\pi\theta)>0\}}\) has first Fourier coefficient \(2/\pi\) and no nonzero even coefficients. Convolution with the Fejér kernel of degree \(2K-1\) keeps the Fourier support native and gives first coefficient \((1-1/(2K))\,2/\pi\). Restricting \(G\) to the old pair at distance one places its smaller eigenvalue at \(1-(1-1/(2K))\,2/\pi\). Consequently the best universal lower constant is at most \(1-2/\pi\). The exact optimum is left open.

The related paper [NativeHigherTuran.md](NativeHigherTuran.md) obtains the ambient support exclusion in other arities. The script here tests (2) with exact Gaussian integers, arbitrary complex coefficients and asymmetric complex Fourier coefficients obeying Hermitian symmetry, including native frequencies represented outside the coefficient support. The analytic inequality (1) is proved above on paper.
