# An effective height bound for five fixed square columns

Let \(c_0,\ldots,c_4\) be distinct integers. Suppose a rational row \(t\) has five rational square roots \(x_i\geq0\) with \(x_i^2=t+c_i\). Write \(q\) for their common reduced denominator, \(X=x_0^2\), \(d_i=c_i-c_0\), and \(C=\max(1,\max_i|d_i|)\). There is an explicit constant \(K_6\), determined by the columns, such that

\[
                         X\leq K_6 q^{4/5}.
\]

The bound holds for every denominator, with arbitrary prime divisors and exponents. More generally, for every integer \(D\geq6\) one can compute \(K_D\) from the columns such that
\[
                       X\leq K_D q^{\,2D/[15(D-5)]}.
\]
In particular, for each \(\varepsilon>0\) this gives an effective exponent \(2/15+\varepsilon\) by taking \(D\geq\max(6,5+\lceil2/(3\varepsilon)\rceil)\). The estimate bounds the real size of a row in terms of its denominator. The denominator may still grow.

## The auxiliary functions and constants

The sixteen sign patterns form the quotient of \(\{\pm1\}^5\) by simultaneous reversal. Write \(0\) for the real pattern with all signs positive. For an even subset \(S\) of the five labels write \(w=|S|/2\), \(x_S=\prod_{i\in S}x_i\), and \(\chi_S(s)=\prod_{i\in S}s_i\). The empty product is one. Let
\[
 F_S(z)=\prod_{i\in S}(1+d_i z)^{1/2},\qquad F_S(0)=1 .
\]
On a branch indexed by \(v\), the radical monomial is \(\chi_S(v)X^wF_S(1/X)\).

Choose a prospective pole branch \(s\ne0\). Set \(m=D-5\) and start with \(P(T)=\sum_{j=1}^D a_jT^j\). For each \(S\) take \(P_S(T)\) to be the polynomial part at infinity of \(P(T)/(T^wF_S(1/T))\). For the five subsets of size four, impose the linear condition that the coefficient of \(T^{-1}\) of this quotient vanishes. With these conditions, \(P_S(T)T^wF_S(1/T)-P(T)\) stays bounded at infinity for every \(S\). For \(w=2\) the discarded terms start at \(T^{-2}\), and for \(w=0,1\) discarding negative powers already suffices.

Define
\[
 H_s=\sum_{S\ {\rm even}}\chi_S(s)P_S(X)x_S.
\]
Character orthogonality gives \(16P(X)+O(1)\) on branch \(s\) and \(O(1)\) on each of the other fifteen branches. Write \(\lambda_s\) for the constant Laurent coefficient on the positive real branch. Require the coefficients of \(z,\ldots,z^{m-1}\) in \(H_s(1/z)-\lambda_s\) on that branch to vanish. Altogether these are at most \(5+(m-1)=D-1\) rational homogeneous equations in \(D\) unknowns. Choose a nonzero rational null vector and scale it to make every \(P_S(T)=\sum_k h_{s,S,k}T^k\) integral. Since \(P\) has zero constant term and is nonzero, its degree is at least one, so \(H_s\) has a genuine pole. For \(D=6\) the real-branch conditions are empty, and one set of coefficient polynomials works for every \(s\). [Degree-six construction and controls](runge-fourteen.md)

Compute a common circle bound and height constant by
\[
 B=\max_{s\ne0}\sum_{S,k}|h_{s,S,k}|(2C)^k(3C)^{|S|/2},
 \qquad K_D=2C\bigl(1+2^{4D}B(2C)^D\bigr).
\]
Every summand has \(k+w\leq D\). In particular the formulas use just integer or rational arithmetic on the columns. For example, the degree-six construction on \((0,1,2,3,4)\) gives \(C=4\), \(B=1{,}253{,}315{,}616\), and \(K_6=44{,}097{,}122{,}978{,}087{,}684{,}800{,}520\). The displayed constants favor direct computation over sharpness.

## The denominator at each branch

If \(p\) occurs in a root denominator with exponent \(e\), all root valuations are \(-e\). This follows from \(x_i^2-x_j^2\in\mathbb Z\) and the valuation of the term of smaller valuation in a difference. Thus all reduced root denominators agree. If \(X=0\), all five squared roots are integers, their rational square roots are integers, and the height bound is immediate.

For an odd \(p^e\parallel q\), the quantities \(x_i/x_0\) equal fixed local signs times the binomial square roots of \(1+d_i/X\) with constant term one. Here \(v_p(1/X)=2e>0\). This defines a projective pattern \(v_p\). For \(2^e\parallel q\) with \(e\geq2\), the same construction works because \(v_2(d_i/X)\geq4\) for nonzero \(d_i\). With \(e=1\), the termwise denominator estimate below suffices without assigning a dyadic pattern.

For each pattern \(v\), let \(Q_v\) be the product of odd \(p^e\parallel q\) with pattern \(v\), also including \(2^{e-1}\) when \(e\geq2\) and the dyadic pattern is \(v\). Then
\[
 q_{\rm eff}=\prod_v Q_v=
 \begin{cases}q& q\ {\rm odd},\\ q/2& q\ {\rm even}.\end{cases}
\]
The factor \(Q_0\) refers to denominator primes at the positive real pattern.

For every \(s\ne0\),
\[
                  2^{2D}Q_s^{\,2D}(H_s-\lambda_s)\in\mathbb Z.             \tag{1}
\]
Indeed, the coefficient of \(z^n\) in \(F_S(z)\) has denominator dividing \(4^n\). For \(n>0\) this follows from \(\binom{1/2}{n}=(-1)^{n-1}\mathrm{Cat}_{n-1}/2^{2n-1}\) and multiplication of power series. In particular, the constant coefficient of \(P_S(X)x_S\) has denominator dividing \(2^{2D}\). Away from \(q\), the raw integer polynomials give integral \(H_s\).

At an odd \(p\) outside branch \(s\), all negative powers of \(z=1/X\) cancel. The remaining convergent series is \(p\)-integral. At an odd \(p\) on branch \(s\), the raw terms have valuation at least \(-2De\). At an inactive dyadic branch with \(e\geq2\), a surviving term \(z^\ell\) from an individual monomial has \(\ell\geq0\) and coefficient index \(n=k+w+\ell\) in \(F_S\). Its valuation including \(z^\ell\) is at least
\[
                -2(k+w)+(2e-2)\ell\ \geq -2D.
\]
On the active dyadic branch the raw estimate is \(-2De\), covered by the initial \(2^{2D}\) together with \((2^{e-1})^{2D}\). For \(e=1\) the raw estimate is \(-2D\) at every branch. These local bounds give (1).

## The real estimate and the exceptional fiber

Put \(r=(2C)^{-1}\). The positive square-root power series define holomorphic functions on a neighborhood of \(|z|\leq r\), because \(|d_i z|\leq1/2\). For \(s\ne0\) the polar cancellation makes \(H_s(1/z)\) holomorphic at \(z=0\). On \(|z|=r\) each factor \(P_S(1/z)x_S\) is bounded in absolute value by its contribution to \(B\). Hence \(|H_s|\leq B\) throughout the disk and \(|\lambda_s|\leq B\). Dividing \(H_s(1/z)-\lambda_s\) by \(z^m\) and applying the maximum-modulus principle gives, for \(X\geq 2C\),
\[
           |H_s-\lambda_s|\leq (B+|\lambda_s|)(2C/X)^m.
\]
If \(H_s\ne\lambda_s\), the nonzero integer in (1) has absolute value at least one. Consequently
\[
 X^m\leq (2C)^m\,2^{2D+1} B\,Q_s^{2D}.                                  \tag{2}
\]

An explicit bound also holds when \(H_s=\lambda_s\). Write \(H_s(1/z)-\lambda_s=\sum_{j\geq \ell} b_jz^j\) with \(b_\ell\ne0\) on the real branch. Then \(m\leq\ell\leq D\). To see the upper bound, take the product of \(H_s-\lambda_s\) over the sixteen projective sign changes. It is a nonzero polynomial in \(X\). Indeed the five distinct \(X+d_i\) have independent square classes in \(\mathbb Q(X)\) by their distinct simple zeros. The sign changes act on the corresponding independent radicals, and each conjugate is nonconstant because it has a pole on one branch. The product is invariant and reduces to a polynomial after replacing each \(x_i^2\) by \(X+d_i\). At real infinity just one conjugate can have a pole of order at most \(D\), while one factor vanishes to order \(\ell\) and the remaining factors stay bounded. For \(\ell>D\) the nonzero polynomial would tend to zero.

The power-series denominator bound gives \(2^{2(D+j)}b_j\in\mathbb Z\) for \(j\geq1\), so \(|b_\ell|\geq2^{-4D}\). Cauchy's estimate on the circle gives \(|b_j|\leq B r^{-j}\) for \(j\geq1\). At a nonzero real root \(z=1/X<r\), division by \(z^\ell\) and summation of the remaining geometric series give
\[
 |b_\ell|\leq B r^{-\ell}\frac{z}{r-z},\qquad
 X\leq r^{-1}\left(1+\frac{B r^{-\ell}}{|b_\ell|}\right)\leq K_D.
\]
This handles every exceptional fiber without enumerating its roots. Alternatively one may clear denominators in the sixteen-conjugate norm and apply the Cauchy root bound directly to the resulting integer polynomial.

Finally choose \(s\ne0\) with \(Q_s\) minimal. Then \(Q_s^{15}\leq q_{\rm eff}/Q_0\). For \(X\leq2C\) or an exceptional fiber use \(X\leq K_D\). Otherwise use (2) and \(K_D\geq2C(2^{2D+1}B)^{1/m}\). All cases yield the sharper statement
\[
                 X\leq K_D (q_{\rm eff}/Q_0)^{\,2D/[15(D-5)]}.
\]

For a sharper column-dependent exponent, compute the actual first nonzero orders \(\ell_s\) at the real branch and put \(L=\sum_{s\ne0}\ell_s\). Each requires at most \(D\) rational Taylor coefficients. If any \(H_s=\lambda_s\), the uniform exceptional bound applies immediately. In every other case inequality (2) holds with \(m\) replaced by \(\ell_s\). Multiplication over all fifteen branches gives
\[
 X^L\leq(2C)^L(2^{2D+1}B)^{15}(q_{\rm eff}/Q_0)^{2D}.
\]
Thus the same \(K_D\) also gives exponent \(2D/L\). Exact rational coefficient calculations give the following values for \(d=(0,1,2,3,4)\). Each control checks the principal parts on all sixteen branches and the dyadic denominators of the real Taylor coefficients through degree \(D\). [Reproduce the coefficient controls](runge_height_controls.py)

| \(D\) | \(m\) | \(L\) | \(2D/L\) | \(B\) |
|---:|---:|---:|---:|---:|
| 6 | 1 | 18 | \(2/3\) | 1,253,315,616 |
| 9 | 4 | 72 | \(1/4\) | 2,514,704,018,519,544 |
