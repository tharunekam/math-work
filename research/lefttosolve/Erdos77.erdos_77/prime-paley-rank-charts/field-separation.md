# A uniform real–rational gap for diagonal fits of ordinary prime Paley graphs

For a field $F$, write $m_F(p)$ for the minimum rank of a $p$ by $p$ matrix over $F$ whose off-diagonal entries are the **prescribed ordinary $0/1$ adjacency values** of $P(p)$; every diagonal value is free. Let $p\equiv1\bmod4$ be prime and put $a=(p-1)/2$, $b=a+1$. Then
$$
m_{\mathbb R}(p)=m_{\mathbb C}(p)=m_{\overline{\mathbb Q}}(p)=b,\qquad
m_{\mathbb Q}(p)\ \ge\ m_{\mathbb Q_p}(p)\ \ge\ 3a/2.
$$
Thus the real and rational minima differ by at least $(p-5)/4$. The lower bound on the right also holds over the fraction field of any unramified discrete valuation extension at $p$. It permits arbitrary negative valuations on the diagonal. No equality on the rational side is asserted. For instance the established $P(17)$ calculation gives rational minimum thirteen whereas the uniform bound gives twelve. This parameter fixes the actual values of all off-diagonal entries.

There is a second conclusion over **every field $K$ of characteristic $p$**. For $0\le t$ with $p\ge4t+9$, the entire locus of diagonals giving rank at most $b+t$ consists exactly of the tuples with at most $t$ actual differences from the scalar $1/2$. A tuple with $s\le t$ changes has rank $b+s$. This identifies the reduced support globally; the [local scheme theorem](README.md) identifies its scheme structure along the rank-$b+t$ stratum.

## The projective characteristic-$p$ calculation

Let $V$ be the $p$ by $b$ Vandermonde matrix of degrees $0,\ldots,a$ evaluated on $\mathbb F_p$. In characteristic $p$ the matrix $B=A+\frac12 I$ is $VCV^T$, where $C$ is the coefficient array of $(1+(X-Y)^a)/2$. The inverse $C^{-1}$ has antidiagonal $\beta_j=2(-1)^j/\binom aj$ and one possible extra entry at $(a,a)$. These numbers and the scalar Paley rank follow by direct polynomial expansion. This use of the defining characteristic belongs to the classical Paley modular rank calculation. [Brouwer–van Eijl](https://doi.org/10.1023/A:1022438616684)

Represent every deviation by a projective pair $[u_i:v_i]$ and set
$$
M=\operatorname{diag}(v)VCV^T+\operatorname{diag}(u).
$$
The affine case has $v_i=1$ and $u_i=d_i-1/2$; $v_i=0$ allows a pole after specialization. Rescaling a projective pair only rescales its row. Let $Z=\{i:u_i=0\}$, $m=|Z|$, and let $s=p-m$ be the total number of nonzero projective deviations. Form
$$
L=\begin{pmatrix}-C^{-1}&V^T\\ \operatorname{diag}(v)V&\operatorname{diag}(u)\end{pmatrix}.
$$
Eliminating its top-left block gives $\operatorname{rank}L=b+\operatorname{rank}M$. Alternatively eliminate the $s$ nonzero $u_i$ and rescale the remaining bottom rows by $1/v_i$. The residual block is
$$
\begin{pmatrix}-C^{-1}-H&V_Z^T\\ V_Z&0\end{pmatrix},
\qquad H=\sum_{i\notin Z}(v_i/u_i)(1,i,\ldots,i^a)^T(1,i,\ldots,i^a).
$$
Here $H$ is Hankel and $V_Z$ has rank $\min(m,b)$. If $s\le a$, then $m\ge b$, so the bordered block has rank $2b$ and $\operatorname{rank}M=b+s$. If $s>a$, then $m\le a$. The border now eliminates $2m$ dimensions; the remaining form is the restriction of $C^{-1}+H$ to the kernel of evaluation at $Z$. With $Q_Z(X)=\prod_{i\in Z}(X-i)$ and $P$ the coefficient matrix of multiplication by $Q_Z$ on polynomials of degree at most $a-m$, this yields
$$\operatorname{rank}M=a+m+\operatorname{rank}\big(P^T(C^{-1}+H)P\big).$$

For an $N$ by $N$ matrix $D$ define its Hankel displacement by $(\Delta D)_{ij}=D_{i+1,j}-D_{i,j+1}$ for $0\le i,j<N-1$. It vanishes on Hankel matrices and has rank at most twice the rank of $D$, since its two terms are submatrices. The matrix $\Delta C^{-1}$ is an invertible $a$ by $a$ antidiagonal matrix: its entries on that antidiagonal are $\beta_{j+1}-\beta_j=\beta_j/(2j+1)\ne0$, $0\le j<a$. The additional entry $(a,a)$ does not occur in either difference term. Multiplication by $Q_Z$ commutes with multiplication by $X$. Hence the displacement after compression is the compression of $\Delta C^{-1}$ by multiplication by $Q_Z$ on the one-degree-shorter space. Its column space has codimension $m$ there. Restricting a bilinear form to a codimension-$m$ subspace lowers its rank by at most $2m$. For a size-one residual matrix the displacement is empty and the same inequality is vacuous. Thus
$$\operatorname{rank}M\ \ge\ a+m+\max(0,(a-2m)/2)\ \ge\ 3a/2.$$
This proves the global residue classification, since $b+t<3a/2$ is equivalent to the stated integer bound $p\ge4t+9$. It also gives minimum at least $b$ in the entire projective parameter space for every $p\ge5$.

The same minimum lower bound holds in characteristic zero. One direct argument homogenizes each row as above over $\mathbb Z_{(p)}$ using the ordinary $B=A+I/2$. The low-rank condition defined by its minors is closed in $(\mathbb P^1)^p$, since each minor is homogeneous in every participating row. A nonempty generic fibre would specialize to the special fibre by properness. Equivalently, any characteristic-zero solution implies one over a number field by the Nullstellensatz, and at a prime above $p$ one can normalize every projective pair to integral coordinates with at least one unit, then reduce. Rank can only drop under this operation. The empty rank-below-$b$ projective special fibre excludes every such solution. Conversely the scalar diagonals $(1\pm\sqrt p)/2$ give rank $b$ over any characteristic-zero field containing $\sqrt p$, by the multiplicity-$a$ eigenvalues of $A$. [Paley graph spectrum](https://cs-www.cs.yale.edu/homes/spielman/sagt/sagt.pdf)

## Uniqueness at the minimum in characteristic zero

For $p\ge13$ and any characteristic-zero field $F$, **rank $b$ is attained exactly by the constant spectral diagonals** $(1\pm\sqrt p)/2$ that belong to $F$. In particular $m_F(p)=b$ if and only if $p$ is a square in $F$. Over the real or complex numbers the two displayed matrices are the only minimizers.

Indeed suppose first the fit is over a number field and choose a place above $p$. The projective residue matrix has rank at most $b$, whereas $3a/2>b$. The global residue classification forces zero projective changes, so all diagonal entries are integral and reduce to $1/2$. The map to the valuation ring factors through the integral local rank-$b$ chart with $s=0$. There the outside scalar $z$ satisfies $z^2=p/4$, and all differences from the chosen outside scalar lie in the square-zero module killed by $p$. The valuation ring is a domain of characteristic zero, so these differences vanish. This proves the claimed form. For arbitrary characteristic-zero $F$, a putative rank-$b$ fit with two unequal diagonal entries gives a point of a finite-type scheme over $\mathbb Q$ defined by the rank minors and by inverting that coordinate difference. By the Nullstellensatz it would also have a point over a number field, which was just excluded. For scalar fits the ordinary spectrum then gives the two asserted values, apart from the distinct top-eigenvalue shift of rank $p-1>b$. [Integral chart, including the scalar case](README.md)

## A first-order obstruction in mixed characteristic

Work in $\mathbb Z_p$ with $B=A+I/2$ now interpreted in characteristic zero. The quadratic character matrix gives
$$B^2=(p/4)I+((p-1)/4)J.$$
For instance $2B=J+(\chi(i-j))_{ij}$; the character matrix kills the constants and its square is $pI-J$ by the usual quadratic-character correlation. Let $[x]$ denote the Teichmüller lift of $x\in\mathbb F_p$ and let $v_j=([x]^j)_x$, with $v_0={\bf1}$. The integral matrix $K$ with columns $v_0,\ldots,v_{a-1}$ reduces to a basis of $\ker(B\bmod p)$. The matrix
$$G=p^{-1}K^TBK\bmod p$$
is well defined. Its only nonzero entries are
$$G_{j,a-j}=\beta_j/4,\qquad 1\le j<a.$$

Here is the scalar calculation. For $1\le j<a$ and for its translate $a+j$, quadratic-character scaling shows $Bv_j=g_jv_{a+j}$ and $Bv_{a+j}=g_{a+j}v_j$ for $p$-adic integer scalars (exponents taken modulo $p-1$ on nonzero vertices). The value at vertex zero vanishes by character orthogonality. Both vectors sum to zero, so $g_jg_{a+j}=p/4$. Modulo $p$, multiplication of the polynomial kernel $(1+(i-x)^a)/2$ by $x^{2a-j}$ gives $g_{2a-j}=-(-1)^j\binom aj/2$, a unit. Thus $g_{a-j}/p=(4g_{2a-j})^{-1}$ and summing $[x]^{2a}$ over the nonzero vertices supplies the additional factor $p-1$. Other exponents sum to zero. Since $B{\bf1}=(p/2){\bf1}$, row and column zero of $G$ vanish as well. This proves the formula. Its displacement is supported on $i+j=a-1$ with $1\le i,j\le a-2$ and with all $a-2$ entries nonzero. In particular $\operatorname{rank}\Delta G=a-2$.

Take any prescribed fit over $\mathbb Q_p$ and write $\delta_i=d_i-1/2$. Let $S$ be the sites where $\delta_i$ is a unit or has negative valuation. At all other sites it belongs to $p\mathbb Z_p$. Projectively reduce each row of $B+\operatorname{diag}(\delta)$ using the integral representative of its pair with at least one unit. If $s=|S|>a$, the preceding dense-change projective bound already gives rank at least $3a/2$. For $s\le a$ pass to the integral augmented matrix
$$
\widetilde M=
\begin{pmatrix}
B+\operatorname{diag}(\delta_i{\bf1}_{i\notin S})&I_S\\
I_S^T&-\operatorname{diag}(\delta_i^{-1}:i\in S)
\end{pmatrix}.
$$
The auxiliary block is invertible over the fraction field even for poles, so $\operatorname{rank}\widetilde M=\operatorname{rank}M+s$. Modulo $p$ the coordinate columns at $S$ are independent modulo the image of $B$, since evaluation on its residue kernel is surjective. The augmented residue kernel therefore consists exactly of $(w,0)$, $w\in\ker(B\bmod p)$ vanishing on $S$. It has dimension $a-s$ and the augmented residue rank is $b+2s$.

Lift a kernel basis by the evaluations of $\widetilde Q_S(X)X^j$, $0\le j<a-s$, at the Teichmüller sites, where $\widetilde Q_S(X)=\prod_{i\in S}(X-[i])$. In a basis containing these vectors, the residue unit block has size $b+2s$, with both off-diagonal blocks divisible by $p$. Thus the first residual form after dividing the Schur complement by $p$ is just the restriction of $\widetilde M/p$ to the lifted kernel, taken modulo $p$; the off-block product makes no contribution at this precision. It is the polynomial compression of $G$ plus a Hankel matrix coming from the small outside diagonal coefficients $\delta_i/p$. If $a-s<2$, the residue unit block alone already gives the desired bound. Otherwise its displacement has rank at least $a-2-2s$, by the same commutation with $X$ and the codimension-$s$ restriction bound. The first residual contributes at least $\max(0,a/2-1-s)$ nonzero Smith entries. Subtract the $s$ auxiliary directions to conclude
$$\operatorname{rank}_{\mathbb Q_p}M\ \ge\ b+s+\max(0,a/2-1-s)\ \ge\ 3a/2.$$
The same proof works after passing to the completion of a discrete valuation field with $v(p)=1$ and arbitrary residue field extending $\mathbb F_p$. In particular, on any fixed number field the lower bound applies at every prime $p\equiv1\pmod4$ unramified in that field, hence at all but finitely many such primes. If a number field supports a fit of rank below $3a/2$, every place of that field above $p$ must have ramification index greater than one.

## Independent checks

The verifier computes the Teichmüller vectors by ordinary modular exponentiation modulo $p^2$, multiplies the original Paley matrix and reduces the first residual explicitly. It checks every predicted entry and displacement rank for eleven primes from 5 to 97, verifies 8,042 actual projective field matrices including every projective tuple at $p=5$, and independently performs 266 two-digit Smith reductions on augmented matrices with unit and pole sites. The local native run exited zero. Source SHA-256 is 7583058e23310d7501c288c27e3a2c94bf5308c762f70a10a68546f1fb795ca7 and stdout SHA-256 is eb72f14c2a078cf5b338aa21c0ab50d1bbb05023e20120e7bf3d87a04662842d. [Verifier](verify-paley-field-gap.js) · [Output](paley-field-gap.json)

The graph and every deciding field in these statements are explicit. The value of the asymptotic diagonal Ramsey limit in the registered Erdős 77 problem remains open.
