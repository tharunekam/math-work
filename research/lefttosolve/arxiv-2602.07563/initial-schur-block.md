# A positive initial Schur–Cohn block of growing size

Let \(p(z)=\prod_{h=1}^N(z-\lambda_h)\) be the monic reciprocal-zero
polynomial of the actual matching numerator, \(N=k(k-1)/2\), and
\(P(z)=z^Np(1/z)\). Write \(p(z)=\sum_{j=0}^N a_jz^{N-j}\), \(a_0=1\),
and \(\delta=|a_N|\). The [Schur–Cohn Gram matrix](SCHUR_GRAM_FRONTIER.md)
is \(G=U^TU-V^TV\) where the upper triangular Toeplitz matrices have
diagonals \((a_0,\ldots,a_{N-1})\) and \((a_N,\ldots,a_1)\), respectively.

For every \(k\ge3\) and \(m,n\ge k\), the first **two** Schur–Cohn pivots
are strictly positive. More generally let \(a=k/m,b=k/n\),
\(g(a,b)=3/2+L(a)+L(b)\), \(L(a)=2\int_0^1(1-x)\log(1-ax)\,dx\).
Thus \(1/2\le g\le3/2\). For every fixed \(\epsilon>0\), uniformly over
all board shapes with sufficiently large \(k\), the leading principal
Gram block of any order
\[
             1\le d\le (2g(a,b)-\epsilon)N/\log k
\]
is positive definite. After congruence by the inverse of its upper
triangular factor \(U_d\), the block differs from the identity by an
operator of norm at most \(\exp(-\epsilon N/2)\) for sufficiently large
\(k\). These are ordered *leading* blocks, hence every preceding Schur
pivot also passes. They do not imply positivity of the full matrix.

## The second pivot for every board

Write \(e_j=(-1)^j a_j\). The unsigned modulus of the second reflection
coefficient is \((e_{N-1}-\delta e_1)/(1-\delta^2)\): its numerator
is nonnegative by the positive path coefficient inequality in the
[Gram reduction](SCHUR_GRAM_FRONTIER.md). The [exact original-zero
sum](original-zero-signed-mean.md) gives \(e_{N-1}=\delta\sum_h\zeta_h\)
and \(\sum_h\zeta_h\le\sum_{i,j}1/\alpha_{ij}
\le S_k=k[(k+1)H_k-k]\), since \(\alpha_{ij}\ge(i-j)/k\).
The determinant is largest at the square; write
\[
 d_k=\prod_{a+b\le k-2}\frac{k(k-a-b-1)}{(k-a)(k-b)},\qquad a,b\ge0.
\]
For \(4\le k\le11\), substitution of these finite rational sums
and products gives \(d_k S_k/(1-d_k^2)\le99/104<1\);
the maximum occurs at \(k=4\). For \(k\ge12\), the earlier factor
bound and AM–GM give \(d_k\le(k-1)!/k^{k-1}\le 2^{-(k-1)}\).
Since \(S_k\le k^3\), the ratio is bounded above by
\(k^3 2^{1-k}/(1-2^{2-2k})<1\) for \(k\ge12\): its numerator decreases
and its denominator increases starting at 12. At \(k=3\) the [known
three-state realization](three-state-realization.md) is strictly Schur
stable: the row sums in its nonnegative matrix are at most \(2/3,5/6,1\),
and row 3 sends mass \(1/3\) to row 1. All row sums of its square
are therefore strictly below one. The Schur algorithm for a strictly
stable monic polynomial gives the stated two strict pivots. For
\(k=2\) there is just the first pivot.

## A small-circle estimate for the ratio of reversed polynomials

Write \(Y\) for the normalized matching cost, \(W=Y-EY\), and
\(M(z)=E e^{zW}\). The [centered real-tilt estimate](uniform-complex-tilt.md)
gives \(E e^{t W}\le e^{Kkt^2}\) for \(|t|\le t_0\) with absolute constants.
For large \(k\), \(M\) is holomorphic and bounded by \(e^K\) on
\(|z|\le k^{-1/2}\). As \(M(0)=1\) and \(M'(0)=0\), Cauchy's estimate
on its Taylor series gives \(|M(z)-1|\le e^K c^2/(1-c)\le1/2\) for
\(|z|\le r=c/\sqrt k\), choosing a fixed sufficiently small \(c>0\).
The holding path expansion has at most \(2k-1\) scales at most one, hence
\(EY\le2k\). It follows that \(|F(z)|=|e^{zEY} M(z)|\ge e^{-2kr}/2\).
Moreover \(|D(z)|\ge(1-r)^{N+k}\ge \exp[-2(N+k)r]\) on the same disk.
Thus \(P=DF\) is nonzero there, and \(1/|P(z)|\le2e^{2(N+2k)r}\). For the other polynomial the
[absolute original-zero mean bound](original-zero-tail.md) gives
\[
 |p(z)|\le\delta\prod_h(1+r|\zeta_h|)
 \le\delta\exp[O(rN\log(2k))].
\]
Here the constants are uniform and the argument includes numerator
factors canceled in the physical transform. By the [signed determinant
formula and its uniform asymptotics](logarithmic-spectral-law.md),
\(\log\delta=-g(a,b)N+O(k\log(2k))\). The analytic ratio \(Q=p/P\)
therefore has
\[
          \max_{|z|=r}|Q(z)|\le\exp[-g(a,b)N+O(k^{3/2}\log(2k))].
\]

## Finite triangular Schur–Cohn factorization

For \(Q(z)=\sum_{j\ge0}q_jz^j\), let \(S_d\) be the nilpotent upper
shift of order \(d\) and \(Q_d=\sum_{j<d} q_j S_d^j\).
The finite polynomial relation \(P(S_d)Q_d=p(S_d)\), valid because
\(S_d^d=0\), reads \(V_d=Q_dU_d\) for the two leading Toeplitz
blocks. Since both are upper triangular the leading principal block
of the full Gram matrix is precisely
\[
       G_d=U_d^T(I-Q_d^TQ_d)U_d.
\]
Cauchy's inequality and \(\|S_d\|\le1\) give
\(\|Q_d\|\le2r^{1-d}\max_{|z|=r}|Q(z)|\).
For \(d\le(2g-\epsilon)N/\log k\), the logarithm of the right-hand side
is at most \(-\epsilon N/2+O(N/\log k+k^{3/2}\log(2k))\), since
\(\log(1/r)=(\log k)/2-\log c\) and \(g\le3/2\). Thus
\(\|Q_d\|^2\le e^{-\epsilon N/2}\) uniformly for sufficiently large
\(k\). The unit diagonal makes \(U_d\) invertible, proving the claim.
An [exact finite checker](check_initial_schur_block.py) verifies the
small-rank rational bound and tests the Toeplitz factorization against
the original recurrence in its [receipt](INITIAL_SCHUR_BLOCK_CHECK.json).
