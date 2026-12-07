# A Schur identity for the substitution $x\mapsto x/(1-x)$

Marcel Novaes's comparison of two formulas for time-delay moments leads to an identity involving partitions and their contents. Two versions appear successively as equations (30) and (31) of the September 2022 preprint. The first retains a factor from the dimension of a symmetric-group representation. The second gives the Schur specialization also used in the author's MathOverflow question. We exhibit a one-box counterexample to the second version and prove the first for every partition, coefficientwise at infinity. The proof evaluates a finite determinant at integer parameter values and interpolates each series coefficient. [Novaes, §4, p. 6](https://arxiv.org/pdf/2209.05963#page=6) · [MathOverflow 414165](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part)

## 1. Definitions and the two normalizations

A partition $\rho=(\rho_1,\rho_2,\ldots)$ is a weakly decreasing sequence of nonnegative integers with finitely many positive parts. Its size is $|\rho|=\sum_i\rho_i$ and its length is $\ell(\rho)=\#\{i:\rho_i>0\}$. The cells of its diagram have coordinates $(i,j)$ with $1\le j\le\rho_i$, and $\rho'_j=\#\{i:\rho_i\ge j\}$ defines its conjugate. The content and hook length of a cell are respectively

$$
c(i,j)=j-i,\qquad h_\rho(i,j)=\rho_i-j+\rho'_j-i+1.
$$

Write $H_\rho=\prod_{(i,j)\in\rho}h_\rho(i,j)$, $D_\rho=\#\{i:\rho_i\ge i\}$ for the number of diagonal cells, and $t_\rho=\prod_{(i,j)\in\rho,\ i\ne j}(j-i)$. We use the rising factorial $(u)_k=\prod_{j=0}^{k-1}(u+j)$ for integers $k\ge0$, and the content product $(u)_\rho=\prod_{(i,j)\in\rho}(u+j-i)$ for partitions. Every empty product equals one.

For $n\ge\ell(\rho)$ and $n\ge1$, the ordinary Schur polynomial in $n$ variables is the alternant quotient

$$
s_\rho(x_1,\ldots,x_n)
=\frac{\det[x_j^{\rho_i+n-i}]_{i,j=1}^n}{\det[x_j^{n-i}]_{i,j=1}^n}.
$$

Setting an extra variable equal to zero preserves the polynomial for shapes of length at most $n$, and gives zero for longer shapes. The substitution coefficients $C_{\lambda\mu}$ are defined in the degree-completed ring of symmetric functions by

$$
s_\lambda\!\left(\frac{x_1}{1-x_1},\frac{x_2}{1-x_2},\ldots\right)
=\sum_\mu C_{\lambda\mu}s_\mu(x).
$$

Concretely, expand in homogeneous degree $k$ using any $n\ge\max(k,\ell(\lambda),1)$ and take the coefficient of $s_\mu$ for $|\mu|=k$. Stability makes the answer independent of $n$. Subsequent specialization to fewer variables keeps the same coefficients for the surviving shapes.

We write $z=N^{-1}$ and expand $1/(N+v)$ as $z/(1+vz)$ at $z=0$. The hook-content evaluation, proved below, gives $s_\mu(1^N)=(N)_\mu/H_\mu$ for integer $N\ge\ell(\mu)$ and hence as a polynomial in $N$. Thus each reciprocal begins in degree $z^{|\mu|}$. Equation (31) in the preprint and the question ask for equality of the series

$$
\sum_\mu C_{\lambda\mu}\frac{t_\mu^2}{s_\mu(1^N)}
\quad\text{and}\quad
\frac{t_\lambda^2}{s_{\lambda'}(1^N)}. \tag{A}
$$

Take $\lambda=(1)$. Its substituted polynomial is $\sum_{r\ge1}p_r(x)$, where $p_r(x)=\sum_i x_i^r$. The first three homogeneous parts are $s_1$, $s_2-s_{11}$ and $s_3-s_{21}+s_{111}$, as follows by expanding the alternants or monomials. The coefficient of $z^3$ in the left series of (A) is finite:

| $\mu$ | $C_{(1),\mu}$ | $t_\mu^2$ | $H_\mu$ | Contribution to $[z^3]$ |
|---|---:|---:|---:|---:|
| $(1)$ | 1 | 1 | 1 | 0 |
| $(2)$ | 1 | 1 | 2 | $-2$ |
| $(1,1)$ | $-1$ | 1 | 2 | $-2$ |
| $(3)$ | 1 | 4 | 6 | 24 |
| $(2,1)$ | $-1$ | 1 | 3 | $-3$ |
| $(1,1,1)$ | 1 | 4 | 6 | 24 |

For example, the size-two summands are $2/[N(N+1)]$ and $-2/[N(N-1)]$. Shapes of size at least four contribute only in degrees four and higher. The six contributions sum to $41$. The right series is $1/N$, whose cubic coefficient is zero.

In equation (30), the factor multiplying $C_{\lambda\mu}t_\mu^2$ is $d_\mu/(|\mu|!(N)_\mu)$, where $d_\mu=|\mu|!/H_\mu$ is the symmetric-group representation dimension. Equivalently, this factor is $1/[H_\mu^2s_\mu(1^N)]$. Since $H_\mu$ varies with $\mu$, passing to (A) changes the sum. The identity with the dimension factor follows from the next theorem. [Novaes, pp. 4–6, after (17) and in (30)–(31)](https://arxiv.org/pdf/2209.05963#page=5)

## 2. A two-parameter identity

**Theorem.** For every partition $\lambda$, in the formal power-series ring $\mathbb Q[a,b][[z]]$ with $N=z^{-1}$,

$$
\boxed{\displaystyle
\sum_\mu C_{\lambda\mu}\frac{(a)_\mu(b)_\mu}{H_\mu(N)_\mu}
=\frac{(a)_\lambda(b)_\lambda}{H_\lambda(N-a-b)_{\lambda'}}.} \tag{1}
$$

In particular, for every partition $\lambda$ one has the dimension-weighted identity

$$
\boxed{\displaystyle
\sum_{\mu\supseteq\lambda} C_{\lambda\mu}\frac{t_\mu^2}{H_\mu(N)_\mu}
=\frac{t_\lambda^2}{H_\lambda(N)_{\lambda'}}.} \tag{2}
$$

Both sums are well-defined coefficientwise. Only shapes with $|\mu|\le k$ contribute at degree $z^k$.

### Alternants, hooks and support

For a strictly decreasing $n$-tuple $v$ write $\Delta(v)=\prod_{i<j}(v_i-v_j)$. Set $\delta_i=n-i$ and $r_i=\mu_i+\delta_i$. Two evaluations used below are

$$
s_\mu(1^n)=\frac{\Delta(r)}{\Delta(\delta)}
=\frac{(n)_\mu}{H_\mu}. \tag{3}
$$

For the first equality put $x_j=e^{t u_j}$ for fixed distinct $u_j$ and let $t$ tend to zero in the alternant quotient. In a determinant of exponentials, expanding in powers of $t$ gives a zero determinant whenever two selected powers agree. The lowest nonvanishing term consequently uses $0,1,\ldots,n-1$. It is the product of the Vandermondes of the exponents and the $u_j$, times the common signed factor $t^{n(n-1)/2}/\prod_{k=0}^{n-1} k!$. Taking the quotient gives the desired ratio.

For the second equality let $g_j=j+n-1-\mu'_j$. In row $i$, the hook lengths are $r_i-g_j$ for $1\le j\le\mu_i$. These $g_j$ are strictly increasing integers in $[0,r_i-1]$. No $g_j$ equals an $r_k$, because $r_k-g_j=\mu_k-j+\mu'_j-k+1$ is positive for $k\le\mu'_j$ and negative otherwise. Exactly $n-i$ of the $r_k$ lie below $r_i$, and $r_i-(n-i)=\mu_i$. Counting shows that the row's $g_j$ exhaust the other integers in $[0,r_i-1]$. Hence $H_\mu=\prod_i r_i!/\Delta(r)$. Also $(n)_\mu=\prod_i r_i!/\delta_i!$ and $\Delta(\delta)=\prod_i\delta_i!$. This proves (3).

For a second partition $\lambda$ of length at most $n$, set $s_i=\lambda_i+\delta_i$ and

$$
F_i(X)=X^{s_i}(1-X)^{n-1-s_i}.
$$

The Vandermonde transformation under $y_j=x_j/(1-x_j)$ gives $\Delta(y)=\Delta(x)\prod_j(1-x_j)^{1-n}$. Clearing the denominator of the substituted alternant thus gives the numerator $\det[F_i(x_j)]$. The coefficient of $x_1^{r_1}\cdots x_n^{r_n}$ in this numerator is

$$
C_{\lambda\mu}=\det\bigl[[X^{r_j}]F_i(X)\bigr]_{i,j=1}^n. \tag{4}
$$

Indeed, when the Schur expansion is multiplied by the original Vandermonde, only the alternant with the prescribed strictly decreasing exponents contains this monomial, and its coefficient there is one.

Formula (4) gives both required support conditions. If $\mu_k<\lambda_k$, then $r_j<s_i$ for $i\le k$ and $j\ge k$. The first $k$ rows are supported on at most $k-1$ columns, so the determinant vanishes. If $D_\mu>D_\lambda$, the first $D_\mu$ target exponents $r_j$ are at least $n$. In each row $i>D_\lambda$, one has $s_i\le n-1$, hence $F_i$ is a polynomial of degree $n-1$. Those $D_\mu$ columns are supported on at most $D_\lambda$ rows, again forcing a zero determinant. Choosing $n$ large enough for both shapes proves

$$
C_{\lambda\mu}\ne0 \quad\Longrightarrow\quad
\lambda\subseteq\mu \ \text{and}\ D_\lambda=D_\mu. \tag{5}
$$

Here containment already rules out $D_\mu<D_\lambda$.

### A terminating determinant

Fix integers $n\ge\max(1,\ell(\lambda))$ and $m\ge\lambda_1+n-1$, with $\lambda_1=0$ for the empty partition. Work in $\mathbb Q(N)$ at $a=-m$, $b=n$. A shape outside the $n$-row, $m$-column rectangle has either the cell $(1,m+1)$ or $(n+1,1)$. The first makes $(-m)_\mu=0$ and the second makes $(n)_\mu=0$. The left side of (1) thus terminates.

Put

$$
M=m+n-1,\qquad S=N-n+1,\qquad w(r)=\frac{(-M)_r}{(S)_r}.
$$

The shifted exponents $r_i=\mu_i+n-i$ of shapes in the rectangle range over all descending $n$-tuples from $\{0,\ldots,M\}$. Splitting rising factorials after the first $\delta_i$ factors in each row gives

$$
\frac{(-m)_\mu}{(N)_\mu}=\prod_i\frac{w(r_i)}{w(\delta_i)}. \tag{6}
$$

The polynomials $q_j(r)=(-M+r)_j$ are monic of degree $j$, $0\le j<n$. The determinant of $[q_j(r_i)]$ equals the Vandermonde determinant in the $r_i$, with the fixed sign from ordering powers by increasing degree. Its ratio to the corresponding determinant at $\delta$ is therefore $\Delta(r)/\Delta(\delta)$.

Combining (3), (4) and (6), each summand in (1) is the product of the two minors indexed by $(r_1,\ldots,r_n)$ of the matrices

$$
A_{ir}=[X^r]F_i(X),\qquad E_{rj}=w(r)q_j(r),
$$

divided by $K=\det[q_j(\delta_i)]\prod_i w(\delta_i)$. Order the common indices by decreasing $r$. The finite Cauchy–Binet formula sums these products of minors to $\det(AE)$. Thus the specialized left side is $\det B_\lambda/K$, where

$$
(B_\lambda)_{ij}=\sum_{r=0}^{M}[X^r]F_i(X)\frac{(-M)_r}{(S)_r}(-M+r)_j .
\tag{7}
$$

The common denominator $K$ is nonzero. It equals $\det B_\varnothing$, since substitution into $s_\varnothing=1$ gives just the empty shape. Evaluating the left side of (1) now amounts to computing $\det B_\lambda/\det B_\varnothing$.

### Evaluation of the determinant

Write $s=s_i$, $p=s-n+1$, and $L=M-s-j$. Our bound on $m$ makes $L\ge0$. In (7), put $r=s+l$. The power-series coefficient is $(p)_l/l!$, also when $p$ is a nonpositive integer. The factor $(-M)_{s+l}(-M+s+l)_j=(-M)_{s+j}(-L)_l$ truncates the new sum at $l=L$. Consequently

$$
(B_\lambda)_{ij}
=\frac{(-M)_{s+j}}{(S)_s}
 \sum_{l=0}^{L}(-1)^l\binom{L}{l}\frac{(p)_l}{(S+s)_l}
=\frac{(-M)_{s+j}(N)_{M-s-j}}{(S)_{M-j}}. \tag{8}
$$

For the second equality, the terminating Chu–Vandermonde sum with lower parameter $c$ equals $(c-p)_L/(c)_L$. To verify it, denote the sum by $T_L(p,c)$. Pascal's rule gives $T_{L+1}(p,c)=T_L(p,c)-(p/c)T_L(p+1,c+1)$. The claimed quotient satisfies the same recurrence and equals one at $L=0$. In (8), $c=S+s$ gives $c-p=N$.

Factor $(-M)_{s_i}(N)_{M-s_i-n+1}$ from row $i$ of (8), and $1/(S)_{M-j}$ from column $j$. The entries that remain are $P_j(s_i)$, with

$$
P_j(u)=(-M+u)_j(N+M-u-n+1)_{n-1-j}.
$$

All $P_j$ have degree at most $n-1$. Writing their coefficients in the monomial basis factors the evaluation matrix into the Vandermonde matrix and a single matrix over $\mathbb Q(N)$ independent of the shape. The coefficient matrix has nonzero determinant because $\det B_\varnothing=K\ne0$ and all extracted factors at $s=\delta$ are nonzero. The ratio of the remaining determinants at $s$ and $\delta$ is therefore $\Delta(s)/\Delta(\delta)=(n)_\lambda/H_\lambda$.

The column factors cancel. The ratios of the first row factors satisfy $\prod_i(-M)_{s_i}/(-M)_{\delta_i}=(-m)_\lambda$. The other row factors contribute

$$
\prod_i\frac{(N)_{M-s_i-n+1}}{(N)_{M-\delta_i-n+1}}
=\prod_{(i,j)\in\lambda}\frac{1}{N+m-n+i-j}
=\frac{1}{(N+m-n)_{\lambda'}}.
$$

The last step uses the sign change of contents under transposition. We have proved that the determinant ratio is $(-m)_\lambda(n)_\lambda/[H_\lambda(N+m-n)_{\lambda'}]$, precisely (1) at the chosen specialization.

### Interpolation and specialization

For fixed $k\ge0$, let $Q_k(a,b)$ be the difference of the two coefficients of $z^k$ in (1). This is a polynomial in $a,b$. On the left only finitely many partitions occur. On the right the reciprocal of each factor $N-a-b+c$ expands as $z\sum_{u\ge0}(a+b-c)^uz^u$. At any fixed integer $b=n\ge\max(1,\ell(\lambda))$, the rational identity just proved implies $Q_k(-m,n)=0$ for every $m\ge\lambda_1+n-1$. Hence $Q_k(a,n)$ is identically zero in $a$. Each coefficient of $a$ in $Q_k$ now vanishes at infinitely many $n$ and is identically zero in $b$. This proves (1).

Finally, $(u)_\rho$ contains exactly $D_\rho$ factors equal to $u$, and $(u)_\rho/u^{D_\rho}$ takes the value $t_\rho$ at zero. By (5), every nonzero summand of (1) has $D_\mu=D_\lambda$. We may therefore divide both sides coefficientwise by $a^{D_\lambda}b^{D_\lambda}$ and evaluate the quotient at $a=b=0$. This gives (2), including the empty partition. Since conjugation preserves hook lengths, its right-hand weight is also $1/[H_{\lambda'}(N)_{\lambda'}]$. This completes the proof.

The dimension factor in (2) accounts for the one-box calculation that led to (A). Multiplying the six entries in the last column of the table by their respective factors $H_\mu^{-2}$ gives $0-\tfrac12-\tfrac12+\tfrac23-\tfrac13+\tfrac23=0$, in agreement with (2).

**Related moment evaluations.** The finite proof above has a probabilistic counterpart. For positive integers $a,b$ and sufficiently large integer $N$, the weights on the two sides of (1) arise from the Schur moments of a Jacobi ensemble and of the transformed eigenvalues $x_i/(1-x_i)$. Fyodorov and Khoruzhenko studied the corresponding matrix integrals. Khoruzhenko records the two normalized moment evaluations as (4) and (5) on slide 10 of his Bonn lectures. [Author's lecture slides, pp. 9–10](https://maths.qmul.ac.uk/~boris/Bonn08.pdf#page=9)
