# A finite determinant proof of the two-parameter identity

Let \((u)_k=u(u+1)\cdots(u+k-1)\), \((u)_\nu=\prod_{(i,j)\in\nu}(u+j-i)\), and let \(H_\nu\) denote the product of hook lengths. Let \(C_{\lambda\mu}\) be the coefficient of \(s_\mu(x)\) in \(s_\lambda(x_i/(1-x_i))\). We prove the formal identity
\[
 \sum_{\mu} C_{\lambda\mu}\,
 \frac{(a)_\mu(b)_\mu}{H_\mu(N)_\mu}
 =\frac{(a)_\lambda(b)_\lambda}{H_\lambda(N-a-b)_{\lambda'}} . \tag{1}
\]
The proof uses terminating finite sums at \(a=-m,\ b=n\), followed by polynomial interpolation at each power of \(1/N\).

## Rectangular truncation

Fix an integer \(n\ge\max(1,\ell(\lambda))\) and an integer \(m\ge\lambda_1+n-1\), taking \(\lambda_1=0\) for the empty shape. Work over the rational function field \(\mathbb Q(N)\). For \(a=-m,\ b=n\) the left side of (1) vanishes termwise outside the rectangle \(\mu\subseteq m^n\). A partition wider than \(m\) contains \((1,m+1)\), a zero factor of \((-m)_\mu\). A partition longer than \(n\) contains \((n+1,1)\), a zero factor of \((n)_\mu\).

Define \(h_i=n-i,\ s_i=\lambda_i+h_i,\ r_i=\mu_i+h_i\), and
\[
 M=m+n-1,\quad S=N-n+1,\quad w(r)=\frac{(-M)_r}{(S)_r}.
\]
As \(\mu\) varies in the rectangle, the \(r_i\) range over all strictly decreasing \(n\)-tuples from \(\{0,\ldots,M\}\). Put \(\Delta(r)=\prod_{i<j}(r_i-r_j)\). By the hook–content formula and the alternant limit,
\[
 \frac{(n)_\mu}{H_\mu}=\frac{\Delta(r)}{\Delta(h)},\qquad
 \frac{(-m)_\mu}{(N)_\mu}=\prod_{i=1}^n\frac{w(r_i)}{w(h_i)}. \tag{2}
\]

The alternant formula for the transformed Schur function gives
\[
 C_{\lambda\mu}=\det\bigl[[X^{r_j}]F_i(X)\bigr]_{i,j=1}^n,
 \qquad F_i(X)=X^{s_i}(1-X)^{-(s_i-n+1)}. \tag{3}
\]
Indeed the transformed Vandermonde contributes \(\prod_j(1-x_j)^{n-1}\) to the numerator, giving rows \(F_i(x_j)\). Extracting the coefficient of the alternant indexed by \(\mu\) then gives (3). Stable Schur coefficients for shapes of length at most \(n\) agree with their \(n\)-variable values.

For \(j=0,\ldots,n-1\), use the polynomials \(q_j(r)=(-M+r)_j\), which are monic of degree \(j\). The ratio \(\det[q_j(r_i)]/\det[q_j(h_i)]\) equals \(\Delta(r)/\Delta(h)\). Multiply (2) and (3), sum over the rectangle, and apply the finite Cauchy–Binet formula, using descending order on \(\{0,\ldots,M\}\). The left side of (1) becomes \(\det B_\lambda/\det B_\varnothing\), where
\[
 (B_\lambda)_{ij}
 =\sum_{r=0}^M [X^r]F_i(X)\, w(r)\,(-M+r)_j . \tag{4}
\]
In fact the common normalizing determinant is \(\det[q_j(h_i)]\prod_i w(h_i)\). It equals \(\det B_\varnothing\) because \(C_{\varnothing\mu}=\mathbf1_{\mu=\varnothing}\), and it is nonzero in \(\mathbb Q(N)\).

## Evaluation of the matrix

Write \(s=s_i,\ p=s-n+1,\ L=M-s-j\). The bound on \(m\) makes \(L\ge0\) for all entries. Substituting \(r=s+l\) in (4) and using \([X^{s+l}]F_i=(p)_l/l!\) gives
\[
 (B_\lambda)_{ij}
 =\frac{(-M)_{s+j}}{(S)_s}
 \sum_{l=0}^L\frac{(-L)_l(p)_l}{l!(S+s)_l}
 =\frac{(-M)_{s+j}(N)_{M-s-j}}{(S)_{M-j}}. \tag{5}
\]
For the second equality the terminating Vandermonde sum is \((c-p)_L/(c)_L\), with \(c=S+s\), hence \(c-p=N\). One elementary proof writes the summand as \((-1)^l\binom{L}{l}(p)_l/(c)_l\). Pascal's rule gives \(T_{L+1}(p,c)=T_L(p,c)-(p/c)T_L(p+1,c+1)\) for its sum. The claimed expression satisfies this recurrence and the initial value \(T_0=1\).

Extract from row \(i\) of (5) the factor \((-M)_{s_i}(N)_{M-s_i-n+1}\), and from column \(j\) the factor \(1/(S)_{M-j}\). What remains is the polynomial evaluation matrix
\[
 P_j(s_i)=(-M+s_i)_j\,(N+M-s_i-n+1)_{n-1-j},
 \qquad \deg P_j\le n-1 .
\]
Its determinant is a constant in \(s_1,\ldots,s_n\) times \(\Delta(s)\), since the matrix factors through the evaluation matrix of the monomial basis. That constant is nonzero by the empty-shape determinant in (4). Thus the ratio of the polynomial determinants at \(s\) and \(h\) equals \(\Delta(s)/\Delta(h)=s_\lambda(1^n)\). The ratio of the extracted row factors is
\[
 \prod_i\frac{(-M)_{s_i}}{(-M)_{h_i}}\,
 \frac{(N)_{M-s_i-n+1}}{(N)_{M-h_i-n+1}}
 =\frac{(-m)_\lambda}{\prod_{(i,j)\in\lambda}(N+m-n+i-j)}
 =\frac{(-m)_\lambda}{(N+m-n)_{\lambda'}} .
\]
Together with \(s_\lambda(1^n)=(n)_\lambda/H_\lambda\), this proves (1) at \(a=-m,\ b=n\) as a rational identity in \(N\).

## Formal continuation and diagonal specialization

Each coefficient of \(z=1/N\) in the difference in (1) is polynomial in \(a,b\). Only \(|\mu|\le k\) can contribute at \(z^k\), and reciprocal factors \(1/(N+u)=z/(1+uz)\) have polynomial coefficients in \(u\). At each fixed \(b=n\ge\max(1,\ell(\lambda))\), the polynomial in \(a\) vanishes at infinitely many \(a=-m\). It is therefore identically zero at each such \(n\). Its coefficients as a polynomial in \(a\) vanish at infinitely many \(n\), proving (1) for indeterminates \(a,b\).

For completeness, (3) shows \(C_{\lambda\mu}=0\) unless \(\lambda\subseteq\mu\) and the diagonal lengths \(d_\lambda,d_\mu\) agree. For arbitrary \(\mu\), one may take \(n\ge\max(1,\ell(\lambda),\ell(\mu))\) when applying (3). If \(\mu_k<\lambda_k\), the first \(k\) rows are zero on columns \(k,\ldots,n\), because their starting exponents exceed the target exponents. If \(d_\mu>d_\lambda\), the first \(d_\mu\) columns, whose target exponents are at least \(n\), vanish on all rows \(i>d_\lambda\), where \(F_i\) is a polynomial of degree \(n-1\). Each condition forces a zero determinant. Containment precludes \(d_\mu<d_\lambda\).

Let \(t(\nu)=\prod_{(i,j)\in\nu,\ i\ne j}(j-i)\). Since \((u)_\nu/u^{d_\nu}\) takes value \(t(\nu)\) at zero, divide (1) coefficientwise by \(a^{d_\lambda}b^{d_\lambda}\) and evaluate at \(a=b=0\). This gives
\[
 \sum_{\mu\supseteq\lambda} C_{\lambda\mu}
 \frac{t(\mu)^2}{H_\mu(N)_\mu}
 =\frac{t(\lambda)^2}{H_{\lambda'}(N)_{\lambda'}} .
\]
Here \(H_{\lambda'}=H_\lambda\) by transposition. Every continuation and specialization in this proof is coefficientwise in \(z\).
