# A global mean-square restriction from the actual Toeplitz permanent

For $n\ge8$, write $D_{ij}=|i-j|$, $A_{ij}=f(|i-j|)$, where $f(0)=0$ and $f$ permutes the distances $1,\ldots,n-1$. Put
\[
  L=\sum_{d=1}^{n-1}(f(d)-d)^2 .
\]
Then
\[
 \frac{\operatorname{per} A}{\operatorname{per} D}
   \ \ge\ 20^{-20/19}\exp\!\left({3L\over64n^2}\right).
\]
In particular every potential counterexample satisfies
$L\le(1280/57)\log(20)\,n^2 <68 n^2$. The estimate compares the actual permanents for all profiles; it does not settle every permutation near the identity.

## Quantitative rearrangement

Use the bilinear rearrangement in the companion note, *A rearrangement bound for every Toeplitz band permutation* (Git blob 11dcecd14f09ce367a9da4f6e8fcc55aea772433). The layer-cake proof has a nonnegative remainder separately at each pair of superlevels of $x,y$. For superlevels below both minima those sets are the full interval. The total gap there is
\[
 \sum_{ij}(A_{ij}-D_{ij})
   =2\sum_d(n-d)(f(d)-d)
   =\sum_d(f(d)-d)^2=L.
\]
The second equality uses $\sum f(d)=\sum d$ and $\sum f(d)^2=\sum d^2$. Thus for all positive vectors
\[
 y^{\mathsf T} A x
 \ \ge\ (y^*)^{\mathsf T}D x^*+(\min y)(\min x)L .
\]

Let $u$ be the positive vector for which $S=\operatorname{diag}(u)A\operatorname{diag}(u)$ is doubly stochastic. Such a symmetric scaling exists by the Sinkhorn--Knopp theorem: the zero-diagonal, otherwise positive support is fully indecomposable at $n\ge3$. Indeed any one row meets $n-1$ columns and two or more rows meet all columns. Uniqueness of the doubly stochastic scaling gives its symmetry; uniqueness of the two diagonal factors up to a constant gives equal diagonal factors after rescaling. The capacity in the companion note satisfies $\operatorname{cap}(A)=(\prod_i u_i)^{-2}$. This follows by change of variables and the fact that a doubly stochastic matrix has capacity 1 by rowwise AM--GM and the constant input. In particular
\[
 (u^*)^{\mathsf T} D u^* \ge n
   \left({\operatorname{cap}(D)\over\operatorname{cap}(A)}\right)^{1/n}.
\]
Set $m=\min u$. Taking $x=y=u$, whose quadratic form is $n$, and using $1-x\le e^{-x}$ gives
\[
                {\operatorname{cap}(A)\over\operatorname{cap}(D)}
                   \ge \exp(m^2 L).
\]

## Bounds for the symmetric diagonal scalings

Write $T=\sum_i u_i$ and $v_i=u_i/T$. Every row has one zero and at most two copies of each positive weight. Its sum is at least $\lfloor n^2/4\rfloor$, by filling the $n$ entries with the smallest available weights. The equation $1=u_i\sum_j A_{ij}u_j$ gives $m\ge1/((n-1)T)$ and $\max u\le1/(m\lfloor n^2/4\rfloor)$. Hence $\max v<4/n$.

For any such row and probability vector $v$ with $\max v\le h$, its mean weight is at least
\[
  \sum_{r\ge1}(1-(2r-1)h)_+\ \ge\ {1\over4h}-{h\over4}.
\]
Indeed at most $2r-1$ entries have weight below $r$. Summing the lower bound through the nearest integer $a$ to $1/(2h)$ yields $a-ha^2\ge1/(4h)-h/4$. Applying it with $h=4/n$ gives $n=u^{\mathsf T} A u\ge T^2(n/16-1/n)$. Since $n\ge8$, $T\le8/\sqrt3$ and $m\ge\sqrt3/(8n)$.

For $A=D$ the scaling is reflection symmetric, by uniqueness. The sequence $(Du)_i$ is convex as a sum of absolute values, and its end values are both $(n-1)T/2$. Thus $m=2/((n-1)T)$ and $\max v<2/n$. The same calculation with $h=2/n$ yields $T\le \sqrt{8/(1-4/n^2)}<3$ and $m\ge2/(3n)$.

## A finite Gaussian comparison for the natural matrix

Let $S$ now be the symmetric doubly stochastic scaling of $D$, let $J$ have every entry $1/n$, and put $B=J-S$. The distance matrix is conditionally negative semidefinite: if $\sum_i c_i=0$, then
\[
 \sum_{ij} |i-j|c_i c_j=-2\sum_{t=1}^{n-1}
                \left(\sum_{i\le t}c_i\right)^2\le0.
\]
It has at most one positive eigenvalue, and an invertible diagonal congruence preserves inertia. Since $S\mathbf{1}=\mathbf{1}$, $S$ is nonpositive on the orthogonal complement. Therefore $B$ is positive semidefinite, $B\mathbf{1}=0$, and $\operatorname{tr} B=1$.

The overlap of any two rows of $S$ is at least $1/20$. Indeed
\[
 \sum_k\min(S_{ik},S_{jk})
 \ \ge\ m^2\sum_k\min(|i-k|,|j-k|)
 \ \ge\ {4\over9n^2}(n^2/8-1/2)\ge1/20 .
\]
For the middle bound, fewer than distance $r$ from either site covers at most $4r-2$ integer sites, and summing $n-(4r-2)$ through the nearest integer to $n/4$ gives at least $n^2/8-1/2$. The usual oscillation contraction follows directly by subtracting the common part of any two row distributions. Thus $\max(Sx)-\min(Sx)\le(19/20)(\max x-\min x)$ for all real $x$. Every nonconstant eigenvector gives an eigenvalue of absolute value at most $19/20$. Consequently the eigenvalues $\lambda_i$ of $B$ satisfy $0\le\lambda_i\le19/20$.

Let $Z$ be a centered circular complex Gaussian vector with covariance $B$. Let $g$ be a standard circular complex Gaussian scalar independent of $Z$, normalized so $|g|^2$ is exponential of mean 1. For any $s\ge0$, the complex Gaussian moment identity gives
\[
 \operatorname{per}(J+sB)
   =\mathbb E\left|\prod_i(g/\sqrt n+\sqrt s\,Z_i)\right|^2 .
\]
The identity follows by pairing each unbarred coordinate with a barred one in the Gaussian moment; the pairings are precisely the permutations. Expanding the product using elementary symmetric functions $e_r(Z)$, the cross terms vanish after integrating the phase of $g$. The coefficient at $s^r$ is
$(n-r)!\,n^{-(n-r)}\mathbb E|e_r(Z)|^2\ge0$.
This identifies the coefficients of the permanent polynomial, and therefore
$\operatorname{per}(J-B)\le\operatorname{per}(J+B)$.

Because $\sum_i Z_i=0$ almost surely, ordinary AM--GM gives
\[
 \operatorname{per}(J+B)
 \ \le\ n^{-n}\mathbb E\left(|g|^2+\|Z\|_2^2\right)^n .
\]
After division by $n!/n^n$, the right-hand side equals
$\sum_{r=0}^n\mathbb E\|Z\|^{2r}/r!$. This is at most
$\mathbb E e^{\|Z\|^2}=\prod_i(1-\lambda_i)^{-1}$, by unitary diagonalization and the exponential moments of the independent Gaussian squares. The function $-\log(1-t)/t$ is increasing on $0\le t<1$. Since $\sum\lambda_i=1$, the product is at most $20^{20/19}$. This proves the finite, dimension-independent bound
\[
       \operatorname{per}(S)\le (n!/n^n)\,20^{20/19}.
\]

## The actual permanent comparison

Scaling a matrix on both sides multiplies its permanent by $(\prod u_i)^2$. The van der Waerden permanent theorem puts the doubly stochastic scaling of $A$ above $n!/n^n$. Apply the preceding upper estimate to the scaling of $D$, and combine with $\operatorname{cap}(A)/\operatorname{cap}(D)\ge\exp(3L/(64n^2))$ to obtain the stated ratio.

Underlying results: R. Sinkhorn and P. Knopp, https://msp.org/pjm/1967/21-2/pjm-v21-n2-p14-s.pdf ; van der Waerden's theorem, https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/encyc/topics/sdr.html . The root conjecture is recorded at https://oeis.org/A085807 .
