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

Let \(\ell\) be any prime dividing \(b\) and coprime to \(k\). Set \(a=\nu_\ell(b)=\nu_\ell(g)\ge1\). Set \(q=\ell-1\) and \(k=qm+r\) with \(0\le r<q\).

* The polynomial \(\ell^{m+\nu_\ell(m!)}Q(x)\) has coefficients integral at \(\ell\). Its reduction modulo \(\ell\) has degree **exactly \(r\)**.
* If \(r=0\), then for every integer \(p\),
  \[
       \nu_\ell(Q(p))=-m-\nu_\ell(m!).
  \]
  Here \(m\ge1\), so \(Q(p)\) differs from every nonnegative integral power of two.
* More generally, if \(m\ge1\), at most \(r\) residue classes \(p\bmod\ell\) can have \(Q(p)=2^{J/b}\). Outside those classes the same exact valuation and denominator separation hold.

Write \(A(z)=\prod_{h=1}^g(1+hz)\) and \(S_i=\sum_{h=1}^g h^i\). For odd \(\ell\) a complete residue block of length \(\ell^a\) gives
\[
      S_i\equiv(g/\ell)\sum_{u=0}^{\ell-1}u^i\pmod{\ell^a}.
\]
Indeed at each lifting step \(u\mapsto u+j\ell^{a-1}\), \(a\ge2\), the sum of the linear corrections vanishes modulo \(\ell^a\) because \(\sum_{j=0}^{\ell-1}j\) is divisible by \(\ell\). All higher corrections contain \(\ell^{2(a-1)}\). Take all \(g/\ell^a\) blocks and use the cyclic group of nonzero residues. This gives \(\nu_\ell(S_i)\ge a\) for \(q\nmid i\), with \(\nu_\ell(S_i)=a-1\) for \(q\mid i\). For \(\ell=2\), pairing the lifts instead gives \(\nu_2(S_i)\ge a-1\) by induction modulo \(2^{a-1}\); \(S_1=g(g+1)/2\) has valuation exactly \(a-1\). These statements suffice because \(q=1\) in that case.

The coefficient of \(z^i\) in the formal logarithm \((\log A)/b\) is \((-1)^{i-1}S_i/(bi)\). Its valuation is at least \(-\nu_\ell(i)-\mathbf 1_{q\mid i}\), with equality at \(i=q\). Expand the exponential of this series. A term at degree \(j=qs+u,\ 0\le u<q\), is described by counts \(h_i\) satisfying \(\sum i h_i=j\). Let the parts divisible by \(q\) have total size \(qG\) and count \(t\le G\). After dividing their sizes by \(q\), the product \(\prod_{q\mid i}(i/q)^{h_i}h_i!\) divides \(G!\): its quotient counts the permutations of \(G\) elements with the prescribed numbers and lengths of cycles. The factor \(q\) is a unit at \(\ell\). Thus these parts cost at most \(t+\nu_\ell(G!)\) in denominator valuation.

The other parts have combined size \(B=q(s-G)+u\), and their product \(\prod i^{h_i}h_i!\) likewise divides \(B!\). For \(B>0\), Legendre's formula gives \(\nu_\ell(B!)\le\lfloor(B-1)/q\rfloor\le s-G\). If \(u=0\), the last valuation is strictly less than \(s-G\). The total coefficient therefore has valuation at least \(-s-\nu_\ell(s!)\). At \(u=0\), any term with such other parts is strictly above the lower bound. If all parts are divisible by \(q\), equality needs \(t=s=G\), so every part must be \(q\). The corresponding term attains exactly \(-s-\nu_\ell(s!)\).

Write \(c_j=[z^j]A^{1/b}\); then \(Q(x)=\sum_{j=0}^k c_j x^{k-j}\). Orders \(j<qm\) have strictly larger valuation than \(-m-\nu_\ell(m!)\), and the coefficient at \(j=qm\) attains that value. The higher orders have at least that valuation. This proves the exact degree claim. The evaluation statements follow from the root bound for polynomials over a field.

Taking \(\ell=2\), every odd \(k\) has \(\nu_2(Q(p))=-k-\nu_2(k!)\) for all integer \(p\): even \(g=bk\) forces \(b\) even. This strengthens the centered argument to a uniform separation. Taking \(\ell=3\), every \(b\) divisible by \(3\) with even \(k\) coprime to \(3\) has \(r=0\), independently of the multiplicity of \(3\) in \(g\). For each prime \(\ell\) there are infinitely many examples, taking \(b=\ell,\ k=(\ell-1)m\) with \(\ell\nmid m\) (for \(\ell=2\), take \(m\) odd). In all cases the rational comparison gap is at least \(1/(b^k k!)\) whenever \(Q(p)\ne 2^{J/b}\).

For \(b=\ell=5,\ k=6,\ g=30\), the only residual classes are \(p\equiv1,3\pmod5\). For \(b=\ell=5,\ k=14,\ g=70\), they are \(p\equiv0,4\pmod5\). Of 75 positive-degree residual polynomials in the included finite test, 45 have no roots over their residue field.

## An odd prime dividing the polynomial degree

Every **odd prime \(\ell\) dividing \(k\)** divides \(Q(p)\) locally at \(\ell\) for every integer \(p\), with no restriction on \(b\). In fact
\[
         Q(x)\equiv\prod_{i=1}^k(x+i)\pmod\ell.
\]
Here all the coefficients of \(Q(x)\) are integral at \(\ell\).

Let \(G(z)=\prod_{i=1}^k(1+iz)\). Group the \(g\) factors of \(A(z)\) by their representatives \(i+sk\) for \(0\le s<b\). In the series \(\frac1b\log(A/G^b)\) the contribution for each \(i\) is
\[
 \sum_{n\ge1}\frac{(-1)^{n-1}}{bn}
          \Big(\sum_{s=0}^{b-1}s^n\Big)
          \left(\frac{kz}{1+iz}\right)^n.
\]
For \(n=1\) the averaged power sum is \((b-1)/2\), an \(\ell\)-integral number. For \(n\ge2\) put \(\beta=\nu_\ell(b)\). The block lifting argument gives \(\nu_\ell(\sum s^n)\ge\beta-1\) if \(\beta>0\); for \(\beta=0\) the inequality already holds. After including the \(k^n\) factor, every term has valuation at least \(n\nu_\ell(k)-1-\nu_\ell(n)\ge1\), since \(\ell\) is odd. The formal exponential of a series in \(\ell z\mathbb Z_\ell[[z]]\) belongs to \(1+\ell z\mathbb Z_\ell[[z]]\): at each positive power \(j\) one has \(j-\nu_\ell(j!)\ge1\). Thus \(A^{1/b}\equiv G\pmod\ell\) coefficientwise. Reading off degrees up to \(k\) proves the claim; the \(k\) consecutive integers \(p+1,\ldots,p+k\) include a multiple of \(\ell\).

Consequently, for **every degree \(k\) with any odd prime divisor**, \(Q(p)\) differs from every integral power of two at every integer \(p\). This includes all \(k\) other than powers of two, even when \(k\) shares all its prime divisors with the root order \(b\). Degree one follows from the first local theorem and degree two has the explicit bound below. The only degrees for which these arguments require additional case information are \(4,8,16,\dots\); some of those are covered by the other local criteria as well. The general Shorey–Tijdeman bound continues to apply in every case. [General terminal root bound](TerminalRootSeparation.md)

## Quadratic degree and the half phase

At every \(k=2\), put \(u=2p+g+1\). The coefficient of the centered constant term gives
\[
                12Q(p)=3u^2-g^2+1 .
\]
If \(3\mid g\), this has \(\nu_3(Q(p))=-1\). If \(3\nmid g\) then \(d_0=(g^2-1)/3\) is a positive integer. Equality \(Q(p)=2^{J/b}\) would give \(u^2-d_0=2^{J/b+2}\). Beukers's Corollary 1 bounds that exponent explicitly by \(435+10\log_2 d_0\); this gives direct bounds for all the remaining integer \(p\) at quadratic degree. [F. Beukers, *On the generalized Ramanujan–Nagell equation I*, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf)

For \(J=gm+g/2\), the previous paper's estimate at precision zero also gives the explicit sublinear asymptotic \(2^R=O_g(p^{4/5})\). Indeed the signed reciprocal difference \(D\) omits the common least exponent, so \(|D|\le2^{-R}\). In the published estimate \(p|D/g|>2^{(2m-432)/10}/24-(g^2+9)\), use \(2^{m+1/2}=K^{1/g}>2^{-1/g}p\). For fixed \(g\) the right side exceeds \(c_gp^{1/5}\) above an explicitly computable threshold. This gives the stated bound under the half-phase assumption. [Half-phase estimate](TerminalRootSeparation.md)

The replay includes 730 repeated-prime valuation tests in addition to 1,830 first-multiplicity tests and 1,890 odd-divisor checks. The executable uses the independent differential recurrence \(b A S'=A'S\) for \(S=A^{1/b}\) and exact integers. It also checks the residual polynomials for positive residual degree, the centered odd roots, and the exact quadratic identity. These are necessary conditions for a collision. The registered adjacent-support statement remains open. [Verification source](verify-terminal-local-primes.cjs) · [Verification output](terminal-local-primes.json)
