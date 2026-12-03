# A counterexample to the logarithmic bound for a triangular matrix equation

Let $n\ge2$, let $A$ be a real skew-symmetric $n\times n$ matrix with spectral norm less than one, and set $M=I+A$. MathOverflow question 387302 asks whether a universal $C$ bounds $\|L\|+\|U\|$ by $C\log n$ whenever $L$ is strictly lower triangular, $U$ is upper triangular, and $LM+MU=I$. We construct a counterexample sequence in dimensions $n=2N$. It satisfies
$$
\|A\|^2<61/64,\qquad
\|L\|\ \ge\ \frac{87}{400}(\lfloor N/2\rfloor+1)^{1/4}-\frac6{25}.
$$
All matrices in the construction are real. Complex vectors enter only in a proof of a numerical-range inequality. [Original question](https://mathoverflow.net/questions/387302/stability-of-matrix-equation)

## 1. Two lower factors whose quotient has large norm

Let $S$ be the $N\times N$ shift with ones on its first subdiagonal. Put $\alpha=1/4$, $b_0=1$, and
$$
b_j=\frac{\alpha(\alpha+1)\cdots(\alpha+j-1)}{j!},\qquad
B=\sum_{j=0}^{N-1}b_j S^j,\qquad G=(B+B^T)/2.
$$
The lower triangular matrix $B$ has diagonal one. Its numerical range has half-angle at most $\pi/8$. Here are the details. For $0<\rho<1$ and $x=(x_0,\ldots,x_{N-1})\in\mathbb C^N$, the scalar
$$
x^*\left(\sum_{j=0}^{N-1} b_j\rho^j S^j\right)x
=\int_0^{2\pi} (1-\rho e^{it})^{-1/4}
      \left|\sum_{j=0}^{N-1}x_j e^{ijt}\right|^2\frac{dt}{2\pi}
$$
follows from Fourier orthogonality and the absolutely convergent binomial series. Use the branch positive on the positive real axis. The argument of $1-\rho e^{it}$ lies strictly between $-\pi/2$ and $\pi/2$, and its modulus is at most two. The integrand’s scalar factor therefore has real part at least $2^{-1/4}\cos(\pi/8)>0$, and imaginary part at most $\tan(\pi/8)$ times its real part in absolute value. Passing to $\rho\uparrow1$ in the finite matrix on the left shows that $G$ is positive definite and
$$
\bigl\|G^{-1/2}(B-B^T)G^{-1/2}/2\bigr\|\le\tan(\pi/8).
$$
Indeed $-iG^{-1/2}(B-B^T)G^{-1/2}/2$ is Hermitian, so taking its scalar quadratic forms gives its operator norm.

For $m=\lfloor N/2\rfloor$, the all-ones vector gives
$$
\|G\|\ \ge\ \sum_{j=0}^{N-1}(1-j/N)b_j
\ \ge\ \tfrac12\sum_{j=0}^{m} b_j
\ =\ \tfrac12\prod_{j=1}^{m}(1+\alpha/j)
\ \ge\ \tfrac12(m+1)^\alpha.
$$
The partial-sum identity follows by induction. Concavity of $u^\alpha$ on $u>0$ gives $(1+1/j)^\alpha\le1+\alpha/j$ for the last estimate.

Write $G=CC^T$ with $C$ lower triangular and positive diagonal. Set $T=C^{-1}$ and define $A_0$ by $I+A_0=TB^TT^T$. Since $TGT^T=I$, the matrix $A_0$ is skew-symmetric and $I-A_0=TBT^T$. The matrix $TG^{1/2}$ is orthogonal. The sector bound thus implies $\|A_0\|\le\tan(\pi/8)=\sqrt2-1<1/2$.

Let $d$ be the diagonal matrix with entries $T_{ii}$. The unit lower factors in the respective LU factorizations of $I+A_0,I-A_0$ are
$$
\ell_+=Td^{-1},\qquad \ell_-=TBd^{-1}.
$$
Indeed the corresponding upper factors are $dB^TT^T$ and $dT^T$. In particular $\ell_-\ell_+^{-1}=TBT^{-1}$. Writing $J_0=G^{-1/2}(B-B^T)G^{-1/2}/2$, orthogonal equivalence gives
$$
\|TBT^{-1}\|=\|G^{-1/2}BG^{1/2}\|=\|(I+J_0)G\|\ge\|G\|.
$$
The last inequality holds because $J_0$ is real skew-symmetric, so $\|(I+J_0)v\|^2=\|v\|^2+\|J_0v\|^2$.

## 2. A two-dimensional coupling

Fix
$$
a=3/4,\quad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
D=\operatorname{diag}(1,-1),\quad H=(5/4)A_0 .
$$
Order $\mathbb R^{2N}$ by node, with the two coordinates of each of the $N$ nodes adjacent. For real $s>0$ put
$$
K(s)=sI_2+aJ,\quad r(s)=\sqrt{s^2+a^2},\quad
M(s)=I_N\otimes K(s)+H\otimes D=sI_{2N}+A .
$$
The two summands in $A=aI_N\otimes J+H\otimes D$ are skew-symmetric and anticommute since $JD=-DJ$. Consequently
$$
\|A\|^2=a^2+\|H\|^2<9/16+25/64=61/64.
$$

Let $P(s)$ be the usual rotation through $\theta(s)=\tfrac12\arctan(a/s)$, with lower-left entry $\sin\theta$. Then
$$
K(s)^{-1}D=\frac1{r(s)^2}\begin{pmatrix}s&a\\a&-s\end{pmatrix}
 =P(s)\operatorname{diag}(1/r(s),-1/r(s))P(s)^T .
$$
For matrices $X,Y$ of size $N$, let $\mathcal D(X,Y)$ have $(i,j)$ block $\operatorname{diag}(X_{ij},Y_{ij})$. Write each two-dimensional change of coordinates below for its simultaneous action on every node. Then
$$
M(s)=K(s)P(s)\mathcal D(I+H/r(s),I-H/r(s))P(s)^T .
$$

Factor $I\pm H/r(s)=\ell_\pm(s)u_\pm(s)$ with unit lower $\ell_\pm$ and upper $u_\pm$. Every leading principal compression is identity plus a real skew-symmetric matrix and hence invertible. These factorizations exist and depend smoothly on $s$ by ordinary Gaussian elimination. The two upper factors have the same diagonal entry at every node because the two scalar matrices are transposes and each pivot is the quotient of successive leading principal determinants. At $s=1$, $r=5/4$ and the factors $\ell_\pm$ are precisely those from Section 1.

Let
$$
K_u(s)=\begin{pmatrix}s&a\\0&(s^2+a^2)/s\end{pmatrix}.
$$
Then $K(s)K_u(s)^{-1}$ is unit lower. Define
$$
X=KP,\quad W=K_uP,\quad
F=X\mathcal D(\ell_+,\ell_-)W^{-1},\quad
E=W\mathcal D(u_+,u_-)P^T.
$$
These are the ordinary scalar unit-lower and upper factors of $M(s)$. Indeed $FE=M(s)$, and $F$ is block lower with diagonal blocks $XW^{-1}=KK_u^{-1}$, which are unit lower. The matrix $E$ is block upper with diagonal blocks equal to the common scalar pivot times $K_u$, which are upper. Thus triangularity holds for every individual scalar index, including the two coordinates within a node.

## 3. A compression of the logarithmic derivative

Primes in this section denote differentiation in $s$. Set
$$
L=F'(1)F(1)^{-1},\qquad U=E(1)^{-1}E'(1).
$$
Since $F$ has constant unit diagonal, $L$ is strictly lower triangular. The matrix $U$ is upper triangular. Differentiation of $M(s)=F(s)E(s)$ at one gives $LM(1)+M(1)U=I_{2N}$.

Write $D_\ell=\mathcal D(\ell_+,\ell_-)$. Logarithmically differentiating $F=XD_\ell W^{-1}$ gives
$$
X^{-1}LX=X^{-1}X'+D_\ell'D_\ell^{-1}-D_\ell(W^{-1}W')D_\ell^{-1}
\qquad(s=1).
$$
Take the block from the first coordinate of all nodes to the second coordinate of all nodes. The middle summand vanishes under this compression because it preserves the two channels. The resulting $N\times N$ matrix is
$$
(X^{-1}X')_{21}I_N-(W^{-1}W')_{21}\ell_-\ell_+^{-1}.
$$
Here the subscripts $21$ denote entries of the original two-dimensional changes of coordinates.

For clarity, $X=KP=rR(-\theta)$ with $R$ the usual rotation, so $(X^{-1}X')_{21}=-\theta'=6/25$ at one. Also
$$
P=\tfrac1{\sqrt{10}}\begin{pmatrix}3&-1\\1&3\end{pmatrix},\qquad
K_u^{-1}K_u'=\begin{pmatrix}1&-21/100\\0&7/25\end{pmatrix}.
$$
The $21$ entry of $P^T(K_u^{-1}K_u')P$ is $-39/200$, and that of $P^TP'$ is $\theta'=-6/25$. Thus $(W^{-1}W')_{21}=-87/200$. The displayed compression equals
$$
\frac6{25}I_N+\frac{87}{200}TBT^{-1}.
$$
The matrix $X$ is a scalar multiple of an orthogonal matrix. Taking the compression cannot increase its conjugate’s norm, so
$$
\|L\|\ \ge\ \frac{87}{200}\|TBT^{-1}\|-\frac6{25}
\ \ge\ \frac{87}{400}(\lfloor N/2\rfloor+1)^{1/4}-\frac6{25}.
$$
This lower bound grows faster than $\log(2N)$. No universal $C$ in the original question exists.

The [numerical cross-check](verify_construction.py) forms the matrices, independently solves the finite triangular equation by ordinary LU differentiation, and compares the predicted compression with the one obtained from the solution. The argument above supplies the all-dimension conclusion.
