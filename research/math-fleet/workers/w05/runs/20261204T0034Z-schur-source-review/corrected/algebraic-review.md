# A Schur identity for the substitution \(x_i\mapsto x_i/(1-x_i)\)

Let \(H_\nu\) be the product of hook lengths of a partition \(\nu\), write \(\nu'\) for its transpose, and define
\[
 (u)_\nu=\prod_{(i,j)\in\nu}(u+j-i).
\]
Take the stable coefficients \(C_{\lambda\mu}\) in the degree-completed Schur expansion
\[
 s_\lambda\bigl(x_1/(1-x_1),x_2/(1-x_2),\ldots\bigr)
 =\sum_\mu C_{\lambda\mu}s_\mu(x).
\]
The following identity holds as a formal power series in \(z=1/N\) with coefficients in \(\mathbb Q[a,b]\):
\[
 \boxed{\quad
 \sum_\mu C_{\lambda\mu}
 \frac{(a)_\mu(b)_\mu}{H_\mu(N)_\mu}
 =
 \frac{(a)_\lambda(b)_\lambda}
 {H_\lambda(N-a-b)_{\lambda'}} .
 \quad} \tag{1}
\]
Each term on the left has order at least \(|\mu|\) in \(z\). The proof below establishes (1) coefficient by coefficient and derives the specialization at \(a=b=0\).

## Two finite-dimensional moments

Fix an integer \(n\ge\ell(\lambda)\), a real \(a>n-1\), and sufficiently large real \(N\). Give \(x\in(0,1)^n\) the probability density proportional to
\[
 \Delta(x)^2\prod_{i=1}^n x_i^{a-n}(1-x_i)^{N-a-n},
 \qquad \Delta(x)=\prod_{i<j}(x_i-x_j).
\]
Put \(y_i=x_i/(1-x_i)\). The Jacobian and the identity
\(\Delta(x)=\Delta(y)\prod_i(1+y_i)^{-(n-1)}\) give a probability density in \(y\in(0,\infty)^n\) proportional to
\[
 \Delta(y)^2\prod_i y_i^{a-n}(1+y_i)^{-N}.
\]
For any fixed \(\eta\) with \(\ell(\eta)\le n\), and all sufficiently large \(N\), the two moments are
\[
 \mathbb E[s_\eta(x)]
 =s_\eta(1^n)\frac{(a)_\eta}{(N)_\eta},
 \qquad
 \mathbb E[s_\eta(y)]
 =s_\eta(1^n)\frac{(a)_\eta}{(N-a-n)_{\eta'}}. \tag{2}
\]

Here is a determinant computation of both. Set \(r_i=\eta_i+n-i\), \(v_i=a-n+r_i+1=a+\eta_i-i+1\), with \(\eta_i=0\) past its length. By the alternant formula, multiplication of \(\Delta^2\) by \(s_\eta\) replaces one Vandermonde determinant by the alternant with row exponents \(r_i\). The integral of two determinants equals \(n!\) times the determinant of the corresponding one-variable integrals, by expansion and permutation of the integration variables. Normalization divides each determinant by its value for \(\eta=\varnothing\).

For the \(x\)-integral, choose the other Vandermonde in the basis \((1-x)^j\), \(0\le j<n\). Put \(w=N-a-n+1\). The entries are
\[
 B(v_i,w+j)=
 \frac{\Gamma(v_i)}{\Gamma(v_i+w+n-1)}\,
 \Gamma(w+j)\,(v_i+w+j)_{n-1-j},
\]
where \((u)_k=u(u+1)\cdots(u+k-1)\). After extracting row and column factors, the columns evaluate monic polynomials in \(v_i\) of degrees \(n-1,n-2,\ldots,0\). Their determinant is a Vandermonde up to a fixed sign. Its ratio to the empty-shape value is
\[
 \prod_{i<j}\frac{\eta_i-\eta_j+j-i}{j-i}=s_\eta(1^n)
\]
by the alternant limit at the all-ones alphabet. The row-factor ratio contributes \((a)_\eta/(N)_\eta\), since \(v_i+w+n-1=N+\eta_i-i+1\). This proves the first moment.

For the \(y\)-integral take the other Vandermonde in the basis \(y^j\), \(0\le j<n\). The entries are
\[
 B(v_i+j,N-v_i-j)
 =\frac{\Gamma(v_i)\Gamma(N-v_i-n+1)}{\Gamma(N)}
 (v_i)_j(N-v_i-n+1)_{n-1-j}.
\]
The last two factors form a polynomial of degree at most \(n-1\) in \(v_i\), for each column \(j\). The polynomial evaluation matrix factors into a Vandermonde matrix and a coefficient matrix independent of \(\eta\). The latter has nonzero determinant, since the empty-shape integral is positive and the empty-shape Vandermonde is nonzero. Normalization again leaves \(s_\eta(1^n)\) from the polynomial matrix. If \(B=N-a-n\), the row-factor ratio now contributes
\[
 (a)_\eta \prod_{i=1}^n\frac{\Gamma(B+i-\eta_i)}{\Gamma(B+i)}
 =\frac{(a)_\eta}{\prod_{(i,j)\in\eta}(B+i-j)}
 =\frac{(a)_\eta}{(B)_{\eta'}} .
\]
This proves the second moment. The \(N\) needed for these integrations can be chosen for any given finite collection of shapes.

## Justification at \(N=\infty\)

Fix a truncation degree \(K\ge|\lambda|\), and take \(n\ge\max(K,1)\). Write \(f(x)=s_\lambda(y)\), and let \(P_K(x)\) be the Taylor polynomial of \(f\) at zero of total degree at most \(K\). Its Schur expansion is exactly \(\sum_{|\mu|\le K} C_{\lambda\mu}s_\mu(x)\), because specialization to \(n\) variables preserves this stable expansion in those degrees.

With \(S=\sum_i y_i\), the estimate
\[
 |f(x)-P_K(x)|\le A_{n,K,\lambda} S^{K+1}
\]
holds throughout \((0,1)^n\). If \(S\le1\), each \(x_i\le1/2\). The function \(f\) has bounded derivatives of order \(K+1\) on \([0,1/2]^n\), so Taylor's theorem on the segment from 0 to \(x\) bounds the error by a constant times \((\sum_i x_i)^{K+1}\le S^{K+1}\). If \(S\ge1\), the polynomial \(P_K\) is bounded on \([0,1]^n\), and homogeneity gives \(|s_\lambda(y)|\le A S^{|\lambda|}\).

The polynomial \(S^{K+1}\) is homogeneous and symmetric. Each term in its finite Schur expansion has a \(y\)-moment of order \(O(N^{-K-1})\) by (2). Thus \(\mathbb E[f(x)-P_K(x)]=O(N^{-K-1})\). Applying the two cases of (2) and \(s_\eta(1^n)=(n)_\eta/H_\eta\) shows that both sides of (1), truncated through \(z^K\), agree for \(b=n\) and every real \(a>n-1\). In this step the finite expressions are rational in \(N\), so the asymptotic estimate forces exact agreement of their first \(K+1\) series coefficients, including the constant terms.

At each fixed order of \(z\), the difference of the proposed coefficients is a polynomial in \(a,b\), because the products \(1/(N+u)\) expand as \(z/(1+uz)\). For every integer \(n\ge\max(K,1)\), that polynomial at \(b=n\) vanishes on an interval of \(a\), hence identically in \(a\). Its polynomial coefficients in \(a\) vanish at infinitely many \(b\), hence identically in \(b\). Taking \(K\) arbitrarily large proves (1).

## Support and the \(a=b=0\) specialization

Write \(d_\nu=\#\{i:\nu_i\ge i\}\) for the number of diagonal cells. The coefficients \(C_{\lambda\mu}\) vanish unless \(\lambda\subseteq\mu\) and \(d_\mu=d_\lambda\). To see this for a given pair, take \(n\ge\max(\ell(\lambda),\ell(\mu),1)\) and apply the alternant formula in \(n\) variables. With \(F_i(X)=X^{\lambda_i+n-i}(1-X)^{i-1-\lambda_i}\) one obtains
\[
 s_\lambda(y)=\frac{\det[F_i(x_j)]_{i,j=1}^n}{\Delta(x)},\qquad
 C_{\lambda\mu}=\det\bigl[[X^{\mu_j+n-j}]F_i(X)\bigr]_{i,j=1}^n .
\]
The first equality uses \(\Delta(y)=\Delta(x)\prod_i(1-x_i)^{-(n-1)}\). The second follows by expansion in the alternant basis. If \(\mu_k<\lambda_k\), the first \(k\) rows have zero entries in columns \(k,\ldots,n\), as their starting exponents exceed all exponents in those columns. Their rank is at most \(k-1\), proving containment.

For \(i>d_\lambda\), the exponent \(i-1-\lambda_i\) is nonnegative and \(F_i\) is a polynomial of degree \(n-1\). Its entries vanish in columns \(j\le d_\mu\), where the requested exponent is at least \(n\). Thus \(d_\mu>d_\lambda\) forces dependent columns. Together with containment this proves the asserted support.

For \(t(\nu)=\prod_{(i,j)\in\nu,\ j\ne i}(j-i)\), the polynomial \((u)_\nu/u^{d_\nu}\) takes value \(t(\nu)\) at \(u=0\), including the empty-product case. Divide (1) by \(a^{d_\lambda}b^{d_\lambda}\). The support assertion makes this division polynomial coefficientwise. Evaluating at \(a=b=0\) yields
\[
 \boxed{\quad
 \sum_{\mu\supseteq\lambda} C_{\lambda\mu}
 \frac{t(\mu)^2}{H_\mu(N)_\mu}
 =
 \frac{t(\lambda)^2}{H_\lambda(N)_{\lambda'}} .
 \quad}
\]
Since \(H_\lambda=H_{\lambda'}\), the right-hand side uses the same denominator convention as the summands. This gives an all-orders proof for that convention. The standard Schur specialization is instead \((N)_\mu/H_\mu\), and the displayed specialization makes no assertion about using that quantity as the denominator.
