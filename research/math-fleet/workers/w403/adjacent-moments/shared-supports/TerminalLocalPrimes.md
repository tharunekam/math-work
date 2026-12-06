# Local obstructions to a power of two in the terminal root polynomial

The registered factorial moments have odd support sizes \(c,n\), terminal orders \(p=\min(c,n+2)\) and \(p+g=\max(c,n+2)\), and common minimum exponent \(R\). In a putative equality with \(g>0\), the leading comparison uses \(K=2^J\) and \(P=F(p)\), where \(F(x)=\prod_{i=1}^g(x+i)\). The gap \(g\) is even. For any common divisor \(b>1\) of \(g,J\), put \(k=g/b\); let \(Q(x)\) be the degree-\(k\) polynomial part of the monic Laurent expansion of \(F(x)^{1/b}\) at infinity.

A gap between \(Q(p)\) and \(2^{J/b}\) gives the effective leading bound \(2^R\le C_g p^{k-1}\). The general proof uses the largest-prime-factor theorem of Shorey and Tijdeman. Here several infinite families have a direct, explicitly computable gap. [Leading comparison and general theorem](TerminalRootSeparation.md)

## Odd polynomial degree

For every odd \(k\), let \(d=b^k k!\), and let \(d_{\rm odd}\) be its odd part. Then
\[
 Q(p)=2^{J/b}\quad\Longrightarrow\quad 2p+g+1\mid d_{\rm odd}.
\]
Indeed \(F\) is even in the centered variable \(y=x+(g+1)/2\). Its monic \(b\)-th root at infinity contains only exponents \(k-2i\), so \(Q\) is odd in \(y\). Its coefficients in \(x\) have denominators dividing \(d\), by the binomial expansion to order \(k\). The primitive linear polynomial \(2x+g+1\) divides \(dQ(x)\) in \(\mathbb Z[x]\) by Gauss's lemma. Evaluation supplies the claimed divisor. In particular every \(p>(d_{\rm odd}-g-1)/2\) gives \(|Q(p)-2^{J/b}|\ge1/d\). This argument applies also to composite \(b\).

## An exact local valuation and its residue classes

Let \(\ell\) be any prime dividing \(b\) and dividing \(g\) exactly once. Set \(q=\ell-1\) and \(k=qm+r\) with \(0\le r<q\).

* The polynomial \(\ell^{m+\nu_\ell(m!)}Q(x)\) has coefficients integral at \(\ell\). Its reduction modulo \(\ell\) has degree **exactly \(r\)**.
* If \(r=0\), then for every integer \(p\),
  \[
       \nu_\ell(Q(p))=-m-\nu_\ell(m!).
  \]
  Here \(m\ge1\), so \(Q(p)\) differs from every nonnegative integral power of two.
* More generally, if \(m\ge1\), at most \(r\) residue classes \(p\bmod\ell\) can have \(Q(p)=2^{J/b}\). Outside those classes the same exact valuation and denominator separation hold.

To prove this, write \(A(z)=\prod_{i=1}^g(1+iz)=1+\sum_{i\ge1}a_i z^i\). Each residue modulo \(\ell\) occurs \(g/\ell\) times. Consequently
\[
       A(z)\equiv(1-z^{\ell-1})^{g/\ell}\pmod\ell .
\]
The first coefficient that is a unit is \(a_q\), and \(a_q\equiv-g/\ell\ne0\pmod\ell\). For a term of degree \(j=qs+u,\ 0\le u<q\), in \(A^{1/b}\), let \(s_i\) be the number of occurrences of \(a_i z^i\). Skip zero coefficients. The valuation of that multinomial term is
\[
 -\sum_i s_i+\sum_i s_i\nu_\ell(a_i)-\sum_i\nu_\ell(s_i!).
\]
In fact \(\nu_\ell(b)=1\), and the factors \(1-hb\) in the falling-binomial numerator are units.

Let \(t\) count occurrences of unit coefficients, and \(L\) count the remaining occurrences. Then \(t\le s\) and \(L\le q(s-t)+u\). The factorial valuations from the unit occurrences sum to at most \(\nu_\ell(t!)\), since the intervening multinomial coefficient is integral. If \(L>0\), Legendre's formula bounds the other factorial valuations by \(\lfloor(L-1)/q\rfloor\le s-t\); if \(L=0\), their sum is zero. The displayed valuation is therefore at least \(-s-\nu_\ell(s!)\). At \(u=0\), every term with \(t<s\) has strictly greater valuation: the nonunit factorial contribution is then strictly less than \(s-t\). The only term with \(t=s\) uses \(a_q^s\), and attains \(-s-\nu_\ell(s!)\).

Write \(c_j=[z^j]A^{1/b}\); then \(Q(x)=\sum_{j=0}^k c_j x^{k-j}\). Orders \(j<qm\) have strictly larger valuation than \(-m-\nu_\ell(m!)\), and the coefficient at \(j=qm\) attains that value. The higher orders have at least that valuation. This proves the exact degree claim. The evaluation statements follow from the root bound for polynomials over a field.

For example, this applies at every third-root comparison \(b=3\) with \(3\mid g,\ 9\nmid g\): even \(g\) makes \(k\) even and \(r=0\). For each prime \(\ell\) there are infinitely many examples, taking \(b=\ell,\ k=(\ell-1)m\) with \(\ell\nmid m\) (for \(\ell=2\), take \(m\) odd). In all cases the rational comparison gap is at least \(1/(b^k k!)\) whenever \(Q(p)\ne 2^{J/b}\).

For \(b=\ell=5,\ k=6,\ g=30\), the only residual classes are \(p\equiv1,3\pmod5\). For \(b=\ell=5,\ k=14,\ g=70\), they are \(p\equiv0,4\pmod5\). Of 75 positive-degree residual polynomials in the included finite test, 45 have no roots over their residue field.

## Quadratic degree and the half phase

At every \(k=2\), put \(u=2p+g+1\). The coefficient of the centered constant term gives
\[
                12Q(p)=3u^2-g^2+1 .
\]
If \(3\mid g\), this has \(\nu_3(Q(p))=-1\). If \(3\nmid g\) then \(d_0=(g^2-1)/3\) is a positive integer. Equality \(Q(p)=2^{J/b}\) would give \(u^2-d_0=2^{J/b+2}\). Beukers's Corollary 1 bounds that exponent explicitly by \(435+10\log_2 d_0\); this gives direct bounds for all the remaining integer \(p\) at quadratic degree. [F. Beukers, *On the generalized Ramanujan–Nagell equation I*, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf)

For \(J=gm+g/2\), the previous paper's estimate at precision zero also gives the explicit sublinear asymptotic \(2^R=O_g(p^{4/5})\). Indeed the signed reciprocal difference \(D\) omits the common least exponent, so \(|D|\le2^{-R}\). In the published estimate \(p|D/g|>2^{(2m-432)/10}/24-(g^2+9)\), use \(2^{m+1/2}=K^{1/g}>2^{-1/g}p\). For fixed \(g\) the right side exceeds \(c_gp^{1/5}\) above an explicitly computable threshold. This gives the stated bound under the half-phase assumption. [Half-phase estimate](TerminalRootSeparation.md)

The executable uses the independent differential recurrence \(b A S'=A'S\) for \(S=A^{1/b}\) and exact integers. It also checks the residual polynomials for positive residual degree, the centered odd roots, and the exact quadratic identity. These are necessary conditions for a collision. The registered adjacent-support statement remains open. [Verification source](verify-terminal-local-primes.cjs) · [Verification output](terminal-local-primes.json)
