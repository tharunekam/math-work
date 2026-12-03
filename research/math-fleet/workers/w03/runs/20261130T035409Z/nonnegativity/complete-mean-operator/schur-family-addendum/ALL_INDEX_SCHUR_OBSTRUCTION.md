# The actual characteristic is not Schur-positive for any index n>=3

This addendum strengthens the degree-four obstruction in
FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md, SHA256
312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e.
That frozen report is unchanged. The normalization is the actual
degree-complete modulus \(n\Pi_n\), not a fixed incomplete prime set.
There is no coefficient scan or full-sign conclusion.

## Theorem

For every integer n>=3, the Frobenius characteristic
\[
\mathfrak F_n=
\sum_{\substack{\lambda\vdash n\\\ell(\lambda)\ {\rm even}}}
\mathcal M_n(\lambda)\,p_\lambda/z_\lambda
\]
is not Schur-positive. Here Schur-positive means that every coefficient
in its Schur-function expansion is a nonnegative real number.

## Proof for even indices

Write n=2m with m>=2. The underlying central function has value one
at the identity: the identity cycle type is \(1^{2m}\), and
\(c_d(1)^{2m}=\mu(d)^{2m}\) equals one on squarefree divisors
and zero otherwise. The squarefree sum is exactly the normalizer.

At the cycle type \((m,m)\), put \(t=v_p(m)\). The local normalized
moment is
\[
\frac{1+\sum_{v=1}^{t}(p-1)^2p^{v-2}+p^{t-1}}
{1+1/p}
=\frac{p^{t+1}+1}{p+1}.
\]
For t=0 the sum is empty and the formula gives one. The displayed
last term is the exponent-(t+1) branch. All larger exponents vanish,
and the actual modulus includes every branch shown because
\(v_p(2m)+1\ge t+1\). Therefore
\[
\mathcal M_{2m}(m,m)
=\prod_{p\mid m}\frac{p^{v_p(m)+1}+1}{p+1}>1.
\]
Each factor is greater than one, and m>=2 has a prime divisor.
Thus the central function has a value greater than its value one
at the identity.

## Proof for odd indices

For odd n>=3, the central function's identity value is zero because
the identity has an odd number of cycles. The two-part type
\((1,n-1)\) is included, however, and has exact moment
\[
\mathcal M_n(1,n-1)=
\prod_{p\mid n-1}\frac1{p+1}>0.
\]
The part one kills every nonsquarefree branch. At a prime dividing
n-1, the squarefree local numerator is \(1-(p-1)/p=1/p\);
after division by \(1+1/p\) it is \(1/(p+1)\).
Every other prime normalizes to one.

## Character bound and implication

For each finite-group irreducible character \(\chi\),
\(|\chi(g)|\le\chi(1)\): a finite-order representing matrix
has eigenvalues of absolute value one. Hence a nonnegative real
linear combination of irreducible characters must obey
\(|f(g)|\le f(1)\). Both cases above violate this inequality.
By the Frobenius character correspondence, their characteristics
cannot have only nonnegative Schur coefficients.

This rules out that cone for every actual target index n>=3.
It does not imply any negative trivial-character coefficient:
the trivial coefficient is exactly \(e_n\), whose full sign is
the separate target. The frozen degree-four calculation remains
useful for a different reason: it shows a Schur-positive squarefree
input becoming non-Schur-positive under the prescribed prime-power
completion, not merely a failed cone at the output.

The local Ramanujan calculation uses the same convention and
normalizer as LOG_MOMENT_REDUCTION.md, SHA256
6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f.
No predecessor was edited, no remote write occurred, and no Lean
or novelty claim is made.
