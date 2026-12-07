# A joint denominator bound for fixed rational-polynomial triangular indices

Let \(P\in\mathbb Q[X]\) have degree \(r\ge1\) and positive leading coefficient \(a\). For those \(k\ge0\) with \(P(10^k)\) a nonnegative integer, form
\[
 m_k=T_{P(10^k)},\qquad T_n=n(n+1)/2.
\]
The map \(D\) reads the absolute differences of successive digits in the ordinary decimal representation of an integer, preserving each difference at the place of the lower of the two digits. Leading zeroes in the resulting word have value zero. Let \(d\) be the part of the reduced denominator of \(a\) coprime to ten, and assume \(d>1\). Then \(U=a^2/2\) has a unique nonterminating decimal expansion. Starting at its first significant digit, take the same differences at the same absolute decimal places, omitting the first digit. Denote the resulting real value by \(\Gamma(U)\).

**Theorem.** Suppose \(\Gamma(U)>0\). If infinitely many eligible \(k\) make \(D(m_k)\) triangular, then \(8\Gamma(U)\) is a positive rational square. Write \(e^2\) for the part of its reduced denominator coprime to ten. Then
\[
                  \max\{p\text{ prime}:p\mid de\}>56{,}598{,}313.
\]
The bound concerns the leading coefficient of the fixed polynomial and the leading output endpoint. The other coefficients can have arbitrary rational denominators. The proof uses the [square-at-powers lemma](../pell/sparse-exponents.md) and the [strict joint bound for affine endpoints](final-suppliers.md).

## Exact decimal blocks for a rational polynomial

More generally, let \(N(X)=A(X)/q\), with \(q\ge1\) an integer and \(A(X)=\sum_{j=0}^m A_jX^j\in\mathbb Z[X]\) of degree \(m\ge1\) with positive leading coefficient. We show that on finitely many eventual arithmetic progressions partitioning the eligible exponents, there are \(k_0,h\) and \(F\in\mathbb Q[Y]\), \(\deg F\le m\) (with the zero polynomial allowed), such that
\[
            D(N(10^{k_0+h\ell}))=F((10^h)^\ell)\qquad(\ell\ge0).
\]
Here eligibility means \(N(10^k)\) is integral. On an additional prescribed integrality condition from another fixed rational polynomial, refine the progressions by its denominator too. For any fixed modulus the sequence \(10^k\) is eventually periodic, since successive powers evolve by multiplication by ten on a finite set. Thus fixing its residue, even at a modulus divisible by two or five, costs only finitely many progressions after a finite initial range.

Put \(X=10^k\), and for \(0\le j\le m+1\) write
\[
  H_j(X)=\sum_{i=j}^m A_iX^{i-j},\qquad
  E_j(X)=\sum_{i<j}A_iX^i,
\]
with missing coefficients zero. Thus \(A=X^jH_j+E_j\). First fix \(X\bmod q\). For \(1\le j\le m\), let \(c_j\) be the least nonnegative residue of \(H_j(X)\bmod q\), replacing zero by \(q\) precisely when \(E_j(X)\) is eventually negative. This sign is fixed at large \(X\), including the possibility \(E_j\equiv0\). Since \(E_j(X)/X^j\to0\), we have
\[
   \left\lfloor N(X)/X^j\right\rfloor=(H_j(X)-c_j)/q.
\]
Indeed, a nonzero residue has distance at least \(1/q\) from either adjacent integer after division by \(q\). At residue zero an eventually negative perturbation lowers the floor by one. Put \(c_0=c_{m+1}=0\). The same formula holds at \(j=0\) by integrality and at \(j=m+1\) because \(0<N(X)<X^{m+1}\) eventually.

Subtracting \(X\) times the next floor gives the actual base-\(X\) digits
\[
 W_j =\left\lfloor N/X^j\right\rfloor-X\left\lfloor N/X^{j+1}\right\rfloor
     =\frac{c_{j+1}X+A_j-c_j}{q},\qquad 0\le j\le m.
\]
Each is an integer in \([0,X)\). In particular \(W_m=(A_m-c_m)/q\) is constant. The other \(m\) digits represent blocks of exactly \(k\) decimal places, including all padding zeroes.

For a block \(W=(b10^k+s)/q\), fix \(C\ge1\) with \(10^C>|s|\), taking one such \(C\) for all the finitely many blocks and phases. Fix \(10^k\bmod q10^C\) by further refinement. Then \(W\bmod10^C\) is fixed, so the last \(C\) digits form a fixed word. The first \(k-C\) digits represent
\[
  \left\lfloor W/10^C\right\rfloor=
   \left\lfloor \frac{b10^{k-C}}q+\frac{s}{q10^C}\right\rfloor .
\]
For \(0<b<q\), a nonintegral first term has distance at least \(1/q\) from an integer, greater than the absolute perturbation. Its floor supplies exactly the first \(k-C\) fractional digits of \(b/q\). If the first term is integral, the digits are those of the terminating expansion when \(s\ge0\), and those of the expansion with trailing nines when \(s<0\). A terminating rational has this boundary for every sufficiently large \(k\). At \(b=0\), the block constraints force \(s/q\) to be a fixed nonnegative integer; its long prefix consists of zeroes. At \(b=q\), they force \(s/q\) to be a fixed negative integer; its long prefix consists of nines. Thus every padded block consists of a prefix of a *fixed eventually periodic decimal sequence* and a fixed suffix. For example, the block \(10^k/2-1\) uses the digits of \(0.4999\ldots\) in its long prefix.

Take an exponent increment \(h\) common to the phase moduli's eventual periods and to the digit periods of every block. After raising the first exponent \(k_0\) on each phase, extending \(k\) by \(h\) appends the same \(h\)-digit word to each long prefix immediately before its fixed suffix. Consequently the exact input word on the phase concatenates fixed words with at most \(m\) growing pieces of the form \(V^\ell\), each with \(|V|=h\). Use ordinary digits for the constant \(W_m>0\). If \(W_m=0\), discard that block entirely; the next block satisfies \(W_{m-1}/10^k\to A_m/q>0\). Its fixed limiting prefix contains a nonzero digit, so increasing \(k_0\) once puts the entire run of leading padding zeroes in a fixed prefix. Strip exactly those zeroes. Internal block padding is retained. For a check on the need for the negative borrow rule, \(N=X^3+(X^2-X)/3-1\) has the exact blocks \(1,0,(X-4)/3,X-1\) at every \(X=10^k\), \(k\ge1\). Here the last three blocks have width \(k\), including the all-zero block.

The difference of each pair of adjacent digits is determined locally, including at boundaries. Increase \(k_0\) by one increment so every growing piece has an initial fixed copy. For each further copy record the edge from the previous copy's last digit to its first digit, and all its internal edges. This contributes repetitions of a fixed \(h\)-digit word; every edge between pieces is fixed. At the first input digit there is no incoming edge. Appending \(\ell\) copies of a length-\(h\) word of integer value \(w\) to a value \(v\) sends it to
\[
   Yv+w\frac{Y-1}{10^h-1},\qquad Y=(10^h)^\ell.
\]
Appending a fixed word is an affine operation with integer coefficients. These operations give the claimed exact polynomial \(F(Y)\), of degree at most the number of growing pieces. Padding in the difference word creates no exception. This argument establishes the polynomial for all \(\ell\ge0\) without interpolation.

## The leading square and the denominator bound

Apply the construction to \(N(X)=P(X)(P(X)+1)/2\), of degree \(m=2r\), also fixing the integrality phase of \(P\). In particular \(m_k/10^{2rk}\to U\). Since \(U\) is nonterminating, it lies strictly between the endpoints of every finite decimal prefix interval containing it. Thus the significant input digits down to any fixed absolute place eventually agree with those of \(U\) after scaling by \(10^{-2rk}\). The corresponding differences agree to that place, and the absolute value of either remaining tail is bounded by the place value at the cut. It follows that
\[
              \lim_{k\to\infty}10^{-2rk} D(m_k)=\Gamma(U)
\]
along the eligible exponents. For rational \(U\) this endpoint is rational because its digit sequence is eventually periodic.

Some phase has infinitely many successes. On it \(D(m_k)=F(Y)\) with \(Y=(10^h)^\ell\) and \(10^k=10^{k_0}Y\). Positivity of \(\Gamma(U)\) gives \(\deg F=2r\) and \(\operatorname{lc}(F)=10^{2rk_0}\Gamma(U)\). At each success \(1+8F(Y)\) is an odd integer square. The square-at-powers lemma gives \(1+8F(Y)=cY^\epsilon H(Y)^2\), with \(c\in\mathbb Q^\times\), \(H\in\mathbb Q[Y]\), \(\epsilon\in\{0,1\}\). Its even degree forces \(\epsilon=0\), and a successful value forces \(c\) to be a rational square. Its leading coefficient \(8\cdot10^{2rk_0}\Gamma(U)\) is therefore a rational square. Dividing by the square \(10^{2rk_0}\) proves the endpoint condition. [Square-at-powers proof](../pell/sparse-exponents.md)

Choose \(t\ge0\) so \(10^t a=A/d\) with \(A\) integral and \(\gcd(A,d)=1\). Moving the decimal point leaves the significant digits unchanged and rescales their place values. Thus \(\Gamma(10^{2t}U)=10^{2t}\Gamma(U)\). This preserves the rational square class of \(8\Gamma\) and all prime-to-ten denominator factors. The rescaled input is \(A^2/(2d^2)\), exactly the endpoint to which the reviewed affine joint bound applies; that bound uses only the two leading digit tails. Equivalently, the slope \(A/d\) can be realized in an affine index \(A(10^k-1)/d\) on multiples of the order of ten modulo \(d\). No assumption on the lower coefficients of the original \(P\) is involved. [Real endpoint and cyclic denominator](affine-construction.md) · [Strict joint bound](final-suppliers.md)

For a nonterminating \(U\), a zero endpoint requires every significant digit of \(U\) to be the same digit \(b\ne0\), since all the difference contributions are nonnegative. Such a real has the form \(b10^j/9\) for an integer \(j\). The prime-to-ten part of the reduced denominator of \(U=a^2/2\) is exactly \(d^2\). Hence a zero endpoint with \(d>1\) requires \(d=3\). For instance \(a=4/3\) gives \(U=8/9\) and \(\Gamma(U)=0\). The full-degree hypothesis is therefore automatic when \(d>3\); the triangular-output problem at zero endpoints is separate.

The finite-block description also applies at terminating leading values, but the strict prime conclusion above assumes \(d>1\) and a positive endpoint. A fixed polynomial violating the necessary endpoint criterion has only finitely many successful exponents; the argument gives no last exceptional exponent. Families with a varying polynomial or a non-polynomial index, and the unrestricted A087597 infinitude question, remain open under this result.
