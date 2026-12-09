# A coefficientwise proof of Novaes's dimension-weighted Schur identity

For a partition $\rho$, write $(u)_\rho=\prod_{(i,j)\in\rho}(u+j-i)$, let $H_\rho$ be the product of hook lengths and let $\rho'$ be the conjugate partition. Use the substitution coefficients defined by $s_\lambda(x_1/(1-x_1),\ldots)=\sum_\mu C_{\lambda\mu}s_\mu(x)$. The following holds in $\mathbb Q[a,b][[N^{-1}]]$:

$$
\sum_\mu C_{\lambda\mu}\frac{(a)_\mu(b)_\mu}{H_\mu(N)_\mu}
=\frac{(a)_\lambda(b)_\lambda}
        {H_\lambda(N-a-b)_{\lambda'}}. \tag{1}
$$

The proof uses two finite-dimensional integrals and a bound on the Taylor remainder. The final specialization gives equation (30) of the September 2022 preprint for every partition. Equation (31) of that preprint and the main MathOverflow display have different weights. [Novaes, printed p. 6](https://arxiv.org/pdf/2209.05963#page=6) · [MathOverflow question](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part)

## 1. Two normalized Schur moments

Temporarily set $b=r$, a positive integer at least $\ell(\lambda)$, and take $a>r-1$. Let $N$ be real and sufficiently large for the finitely many moments in use. On $(0,1)^r$, give $X$ the joint density proportional to

$$
\Delta(x)^2\prod_{i=1}^r x_i^{a-r}(1-x_i)^{N-a-r}.
$$

Set $Y_i=X_i/(1-X_i)$. The Jacobian contributes $(1+y_i)^{-2}$ per variable. The squared Vandermonde contributes $(1+y_i)^{-2(r-1)}$ per variable in addition to $\Delta(y)^2$. Therefore $Y$ has density proportional to $\Delta(y)^2\prod_i y_i^{a-r}(1+y_i)^{-N}$ on $(0,\infty)^r$.

For either weight, use the Schur alternant to replace one Vandermonde by the determinant with exponents $k_i=\nu_i+r-i$. Use exponents $j=0,\ldots,r-1$ in the other determinant. By expanding both determinants and applying Fubini (Andréief's identity), the normalized integral of $s_\nu$ equals a determinant of scalar moments divided by the determinant obtained with $\nu=0$. Ordering signs and $r!$ cancel in this ratio. Put $z_i=a+\nu_i-i+1$.

For the $X$ integral, set $q=N-a-r+1$. The entry in row $i$, column $j$ is the Euler beta integral $B(z_i+j,q)$. Using the rising factorial $u^{\overline{k}}=u(u+1)\cdots(u+k-1)$, this entry is

$$
\frac{\Gamma(q)\Gamma(z_i)}{\Gamma(z_i+q+r-1)}
 z_i^{\overline j}(z_i+q+j)^{\overline{r-1-j}}.
$$

After extracting the gamma factors, the columns are polynomials in $z_i$ of degree at most $r-1$. Their determinant is a scalar multiple of the Vandermonde in the $z_i$, by expressing each column in the monomial basis. Its scalar is independent of $\nu$ and nonzero, since the empty-partition moment determinant equals a nonzero multiple of the positive ensemble mass. The Vandermonde ratio is the Weyl dimension $s_\nu(1^r)=(r)_\nu/H_\nu$. The remaining row-factor ratio is

$$
\prod_{i=1}^r \frac{(a-i+1)^{\overline{\nu_i}}}
 {(N-i+1)^{\overline{\nu_i}}}=\frac{(a)_\nu}{(N)_\nu}.
$$

For the $Y$ integral the scalar moment is $B(z_i+j,N-z_i-j)$. Its form after the same factorization is

$$
\frac{\Gamma(z_i)\Gamma(N-z_i-r+1)}{\Gamma(N)}
 z_i^{\overline j}(N-z_i-r+1)^{\overline{r-1-j}}.
$$

The Vandermonde argument again gives $s_\nu(1^r)$. The second gamma factor contributes the ratio $\prod_{i=1}^r\prod_{h=1}^{\nu_i}(N-a-r+i-h)^{-1}$. This is the reciprocal of $(N-a-r)_{\nu'}$, since transposition reverses contents. The two moment formulas are therefore

$$
\mathbb E[s_\nu(X)]=\frac{(r)_\nu(a)_\nu}{H_\nu(N)_\nu},
\qquad
\mathbb E[s_\nu(Y)]=\frac{(r)_\nu(a)_\nu}{H_\nu(N-a-r)_{\nu'}}. \tag{2}
$$

For the $Y$ integral, $N>a+r+\nu_1-1$ ensures convergence of every determinant entry. For the $X$ integral it suffices to have $N>a+r-1$. The $X$ formula also follows from the normalized Schur specialization of Kadell's integral. [Ruzza, Theorem 2.1 and Lemma 2.4](https://sigma-journal.com/2023/100/sigma23-100.pdf)

## 2. Justifying the infinite identity one coefficient at a time

Fix $d\ge|\lambda|$ and let $T_d$ be the Taylor polynomial through total degree $d$ of $F(x)=s_\lambda(x_1/(1-x_1),\ldots,x_r/(1-x_r))$. Thus $T_d=\sum_{|\mu|\le d}C_{\lambda\mu}s_\mu(x)$ in $r$ variables. Shapes of length greater than $r$ have zero specialization and their terms in (2) also vanish because $(r)_\mu=0$.

Let $u=\max_i x_i$ and $v=\max_i y_i=u/(1-u)$. On $u\le 1/2$, analyticity on the larger unit polydisk gives a uniform bound $|F-T_d|\le K u^{d+1}\le K v^{d+1}$. On $u\ge1/2$, the polynomial $T_d$ stays bounded on the cube and $v\ge1$. Homogeneity and positivity of Schur coefficients in the monomial basis give $|F(x)|\le s_\lambda(1^r)v^{|\lambda|}$. Together these facts yield a constant, independent of $N$, for which

$$
|F(x)-T_d(x)|\le K'v^{d+1}\le K's_{(d+1)}(Y).
$$

The last inequality follows from the pure-power monomials in the one-row Schur polynomial. Its exact $Y$ moment in (2) is $O(N^{-(d+1)})$ at fixed $a,r,d$. Applying (2) to $F$ and to the finite polynomial $T_d$ thus proves (1) through $N^{-d}$ for these $a,r$. This argument requires no convergence of an infinite sum of integrated Schur polynomials at fixed $N$.

Each coefficient of (1) is polynomial in $a,b$. On the left only $|\mu|\le d$ contribute to degree $N^{-d}$ because $(N)_\mu$ is monic of degree $|\mu|$. On the right each denominator factor expands as $N^{-1}\sum_{k\ge0}(a+b-c)^kN^{-k}$, with $c$ a content of $\lambda'$. For each integer $r\ge\max(1,\ell(\lambda))$, the coefficient identity holds for all real $a>r-1$, hence for all $a$ as a polynomial. It then holds identically in $b$ by specializing $b$ at infinitely many such $r$. Degrees $d<|\lambda|$ vanish on both sides. This proves (1) in the stated formal series ring.

## 3. The diagonal limit and the original dimension weight

Let $D_\rho$ count diagonal boxes, and let $t_\rho$ be the product of nonzero contents. Then $(u)_\rho=u^{D_\rho}(t_\rho+O(u))$. In the substitution coefficient, increasing the Durfee size forces $C_{\lambda\mu}=0$. Here is a derivation that also fixes the factorial in the skew-tableau expression.

In sufficiently many variables set $V=\sum_i x_i^2\partial_{x_i}$. Its formal time-$t$ flow sends each $x_i$ to $x_i/(1-tx_i)$. Acting on the Schur alternant numerator raises one column exponent $k_i=\lambda_i+r-i$ by one with coefficient $k_i$. A repeated exponent gives a zero determinant. For the denominator $V\Delta=(r-1)p_1\Delta$, as follows by differentiating its linear factors. Subtract the denominator contribution using the one-box Pieri formula $p_1s_\lambda=\sum_{\square}s_{\lambda+\square}$. The coefficient of an addable box in row $i$ is $k_i-(r-1)=\lambda_i+1-i=c(\square)$. Hence

$$
 V s_\lambda=\sum_{\square\text{ addable}}c(\square)s_{\lambda+\square}.
$$

In degree $m=|\mu|-|\lambda|$, the substitution is $V^m/m!$. Paths adding one box at a time are the standard tableaux of the skew shape. Thus $C_{\lambda\mu}=f^{\mu/\lambda}\prod_{\square\in\mu/\lambda}c(\square)/m!$ for $\mu\supseteq\lambda$, and zero otherwise. This gives the asserted diagonal vanishing. The factorial here is the difference-of-sizes factorial. In the first edit of the MathOverflow question, the prefactor printed instead is $|\lambda|!/|\mu|!$; for $\lambda=(1),\mu=(3)$ it would incorrectly give $1/3$ where the actual coefficient is $1$. [Stanley, supplementary solutions to Chapter 7, problem 87](https://math.mit.edu/~rstan/ec/ch7suppsol.pdf) · [MathOverflow, first edit](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part)

For every nonzero summand of (1), $D_\mu=D_\lambda$. After dividing by $(ab)^{D_\lambda}$, set $a=b=0$ coefficient by coefficient. Since all coefficients have already been proved polynomial after cancellation, the operation is algebraic and no limiting integrals occur. The result is

$$
\boxed{\displaystyle
\sum_{\mu\supseteq\lambda} C_{\lambda\mu}
\frac{t_\mu^2}{H_\mu(N)_\mu}
=\frac{t_\lambda^2}{H_\lambda(N)_{\lambda'}}.}
$$

Since $1/H_\mu=d_\mu/|\mu|!$, this proves the dimension-weighted equation (30) of the arXiv preprint in the large-$N$ coefficientwise sense. The argument establishes an ordinary mathematical proof. Its priority and any machine formalization are separate matters.

As an arithmetic check of the parameter shifts and the transposition, at $a=5/2$, $b=2$ the two sides of (1) agreed in every degree through $N^{-11}$ for $\lambda=(2,2),(3,2),(3,3)$. This finite calculation recovered the substitution coefficients directly from the two-variable Schur polynomial $s_{(u,v)}(Y)=\sum_{j=v}^u Y_1^jY_2^{u+v-j}$ by multiplying its substituted expansion by $x_1-x_2$ and extracting monomial coefficients.
