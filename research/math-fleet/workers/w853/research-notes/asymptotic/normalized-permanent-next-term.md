# A uniform next term for the normalized permanent

This finite-matrix estimate uses the Gaussian rook-polynomial method introduced by McCullagh and developed by Alexander Divoux and Shouda Wang. The covariance tilt and the degree counting below follow their Section 3.2. The explicit correction and the uniform remainder on a complex matrix neighborhood will be used in the W853 comparison. See https://arxiv.org/pdf/2610.23755v1 , especially Lemmas 3.6 and 3.7 and Proposition 3.8.

Let $E$ be a complex symmetric $n\times n$ matrix with zero row and column sums. Suppose $\|E\|_{\rm max}\le C/n$, $\|E\|_{\rm op}\le q<1$, and $\|E\|_*\le C$, where the last norm is the sum of the singular values. All constants in this note are uniform at fixed $C,q$. Write
\[
 p(E)={n^n\over n!}\operatorname{per}(J+E),\qquad
 d_E(t)=\det(I-t^2E^2)^{-1/2},\qquad
 \Omega=\begin{pmatrix}0&E\\E&0\end{pmatrix},\quad
 \Gamma=\Omega(I+\Omega)^{-1},\quad g_i=\Gamma_{ii}.
\]
Here $J_{ij}=1/n$. In determinant powers the branch is obtained continuously from $t=0$. Define
\[
 W(E)=-{3\over4}\sum_i g_i^2+
  {1\over18}\sum_{i\ne j}
    \left(9g_i g_j\Gamma_{ij}+6\Gamma_{ij}^3\right),\qquad
 V(E)=W(E)+{d_E''(1)\over2n\,d_E(1)}.
\]
Indices in $W$ range over the $2n$ coordinates. Then
\[
             p(E)=d_E(1)\{1+V(E)+O(n^{-2})\},\qquad V(E)=O(n^{-1}).
\]
The normalized error is analytic in $E$ wherever the hypotheses hold with slack. Equivalently, on holomorphic matrix families the uniform remainder is a holomorphic function after the indicated terms are subtracted.

## A uniform analytic bound

Let $r_k(E)$ be the sum of all $k$-row, $k$-column permanental minors, with $r_0=1$, and put $R_E(t)=\sum_k r_k(E)t^k$. Selecting entries of $E$ in the permanent gives
\[
 p(E)=\sum_{k=0}^n a_k,\qquad a_k={n^k\over(n)_k}r_k(E).
\]
For some fixed $\rho>1$, chosen so $\rho q<1$, we have $\sum_k\rho^k|a_k|\le C_1$. To see this, take a singular value decomposition $E=U\Sigma V^*$ and a vector $z$ of independent standard circular complex Gaussians. Put $X=U\sqrt\Sigma z$, $Y=V\sqrt\Sigma z$. Their cross covariance is $E$. Each vector has coordinate sum zero almost surely, by the zero row and column sums of $E$. Write $C_X,C_Y$ for their individual covariances. By the complex Gaussian pairing formula $r_k(E)=\mathbb E e_k(X)\overline{e_k(Y)}$, where $e_k$ is the elementary symmetric polynomial. Cauchy--Schwarz for the expectations and then for the index sum bounds $\sum_k\rho^k|a_k|$ by $\sqrt{p(\rho C_X)p(\rho C_Y)}$; the latter two polynomials have nonnegative coefficients in $\rho$.

For example, with $g$ an independent standard circular complex Gaussian,
\[
 p(\rho C_X)
 ={n^n\over n!}\mathbb E\prod_i |g/\sqrt n+\sqrt\rho X_i|^2
 \le {1\over n!}\mathbb E(|g|^2+\rho\|X\|^2)^n
 \le\prod_j(1-\rho\Sigma_{jj})^{-1}.
\]
The first inequality is AM--GM using $\sum X_i=0$. The second follows by expanding the power and using the exponential moments of independent Gaussian squares. The product is bounded using $\sum\Sigma_{jj}\le C$ and $\rho q<1$. The same proof applies to $Y$. It follows that $R_E(t)$ is uniformly bounded on $|t|\le\rho$. The function $d_E(t)$ and its reciprocal are also bounded there: expand the log determinant in powers and use $\|E\|_{\rm op}\le q$, $\|E\|_F=O(1)$.

## Isolating the two terms of order $1/n$

Use the power series $r(w)=(1+w)\exp(-w+w^2/2)=1+w^3/3-w^4/4+\cdots$. For the scalar variable $t$ let $\Gamma_t=t\Omega(I+t\Omega)^{-1}$. In power series at $t=0$ one has
\[
 R_E(t)/d_E(t)=\mathbb E_{\Gamma_t}\prod_{i=1}^{2n}r(Z_i).
\]
The right hand side uses formal centered Gaussian moments with pairing matrix $\Gamma_t$. For verification, the Gaussian pairing matrix $t\Omega$ for $(\sqrt t X,\sqrt t\,\overline Y)$ computes $R_E(t)$ from the product of $1+Z_i$. The linear sum of these coordinates vanishes. Factor each $1+Z_i$ into $r(Z_i)\exp(Z_i-Z_i^2/2)$. Completing the Gaussian square under $\exp(-\sum Z_i^2/2)$ multiplies by $\det(I+t\Omega)^{-1/2}=d_E(t)$ and replaces the pairing matrix by $\Gamma_t$. The completing-square identity follows by applying both sides to $\exp(h^{\mathsf T}Z)$ and comparing coefficients in $h$. It holds as a power series for every complex symmetric pairing matrix: the identities in each homogeneous degree are polynomial identities, valid first for real positive definite matrices.

A term with $v$ distinct selected sites and total degree $2e$ in the variables $Z$ has $v\le\lfloor 2e/3\rfloor$. Its Wick pairing uses $e$ entries of $\Gamma_t$. For any fixed $\theta$ with $q<\theta<1$, each Taylor coefficient of order $m\ge1$ of each entry of $\Gamma_t$ is bounded by $(C_2/n)\theta^{m-1}$. For $m=1$ use the entry bound. For $m\ge2$ the coefficient is, up to sign, an entry of $\Omega^m$; bound its two end factors by row and column Euclidean norms $O(n^{-1/2})$ and the middle powers by $q^{m-2}$.

For clarity, at Taylor degree $k$ in $t$, the sum of absolute contributions with specified $e,v$ is at most
\[
 C_3^e(e/n)^{e-v}{k-1\choose e-1}\theta^{k-e}
 \qquad (1\le v\le2e/3,\ e\le k).
\]
Choose the labels in at most $(2n)^v/v!$ ways. Cauchy's bound at radius $\sqrt d$ gives $|[w^d]r(w)|\le(C_4/\sqrt d)^d$ for $d\ge3$. For an ordered composition $d_1+\cdots+d_v=2e$, convexity of $d\log d$ bounds the product of these coefficients by $C_5^e(v/(2e))^e$. There are at most $2^{2e}$ ordered compositions and $(2e-1)!!\le(2e)^e$ pairings. Use $v!\ge(v/\exp(1))^v$. Finally distribute $k$ positive Taylor degrees among the $e$ pairing factors. These bounds give the displayed estimate, including the separation by $e,v$.

The sole contribution $e=2,v=1$ is $-3\sum_i(\Gamma_t)_{ii}^2/4$. For $e=3,v=2$ both sites have degree three. The three-cross-pair and the one-cross-pair contractions give respectively $6(\Gamma_t)_{ij}^3$ and $9(\Gamma_t)_{ii}(\Gamma_t)_{jj}(\Gamma_t)_{ij}$, each multiplied by $1/18$ when summing ordered pairs $i\ne j$. Denote these two exact contributions together by $W_t$. In particular $W_1=W(E)$.

Uniformly for $t$ in a fixed complex neighborhood of 1,
\[
                 R_E(t)/d_E(t)=1+W_t+O(n^{-2}).
\]
Here is the tail estimate. First work at $t=1$. Cut Taylor degree at $K=c\log n$ with $c$ a sufficiently large fixed constant. The normalized function $R_E(t)/d_E(t)$ is bounded on $|t|\le\rho$, as is $W_t$ there after reducing $\rho>1$ slightly. Indeed $\Gamma_t$ has entries $O(1/n)$, Frobenius norm $O(1)$ and bounded sum of absolute diagonal entries, by its power series and the trace bound on $E$. The sum of Taylor coefficients beyond $K$ in the normalized function and in $W_t$ is $O(n^{-3})$ by Cauchy's estimate. For $k\le K$ sum the preceding combinatorial bound over $k\ge e$, using $\sum_{k\ge e}{k-1\choose e-1}\theta^{k-e}=(1-\theta)^{-e}$. The residual case $e=3,v=1$ is $O(n^{-2})$. For $4\le e\le6$ one has $e-v\ge2$. For $7\le e\le K$ the sum is bounded by $\sum_{e=7}^K e[C_6(K/n)^{1/3}]^e=o(n^{-2})$. The same bounds hold on a fixed neighborhood of 1 by replacing $E$ by $tE$ with a slightly smaller spectral and convergence margin. In particular $W_t=O(n^{-1})$ there: bound the squared diagonal sum and the cubic entry sum by $O(1/n)$, and use $\|\operatorname{diag}\Gamma_t\|_2=O(n^{-1/2})$ for the term with two diagonal factors.

## Restoring the falling-factorial factors

Set $b_k=(n)_k/n^k$ and $h_k=k(k-1)/(2n)$. The product bounds $1-h_k\le b_k\le e^{-h_k}$ give $0\le1-b_k(1+h_k)\le h_k^2$, also when $h_k>1$. The uniform exponential tail for $a_k$ therefore gives
\[
 p(E)=R_E(1)+{1\over2n}R_E''(1)+O(n^{-2}).
\]
The previous neighborhood estimate and Cauchy's derivative bound imply $R_E''(1)=d_E''(1)+O(n^{-1})$. Combining the formulas proves the stated expansion. This argument uses finite matrices and uniform estimates; it requires no assumed remainder rate in a formal infinite expansion.
