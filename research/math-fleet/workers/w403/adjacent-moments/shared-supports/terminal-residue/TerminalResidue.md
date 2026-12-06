# A congruence for the polynomial part of a consecutive product

Let \(b\ge2\) and \(k\ge1\) be integers and set \(g=bk\). Let \(Q_{k,b}(X)\) be the polynomial part at infinity of the monic Laurent expansion of
\[
       \left(\prod_{i=1}^{g}(X+i)\right)^{1/b}.
\]
The terminal comparison asks when \(Q_{k,b}(p)\) can equal \(2^{J/b}\) for an integer \(p\). In degrees \(k=16\) and \(k=1024\), the congruence below, together with the earlier local valuation for \(3\mid b\), excludes equality for every \(b\) when \(J/b\) is odd. It also excludes the degree-eight example \(b=7\). The original equality of moments has further cases.

## The residue formula

Suppose \(\ell\) is an odd prime with \(g\equiv s\pmod\ell\) for \(s=1\) or \(-1\). Write
\[
       q=\ell-1,\qquad e=s/b,\qquad t=(k-e)/\ell,\qquad m=\lfloor k/q\rfloor .
\]
Both \(e,t\) are \(\ell\)-adic integers. For an integer \(p\), let \(v=p+1\bmod\ell\) if \(s=1\), and \(v=p\bmod\ell\) if \(s=-1\). Then
\[
 Q_{k,b}(p)\equiv
 \begin{cases}
  0,&v=0,\ q\nmid k,\\
  (-1)^m\binom{t}{m},&v=0,\ q\mid k,\\
  v^k(-1)^m\binom{t-1}{m},&v\ne0
 \end{cases}\quad(\bmod\ell).
\]
The binomial residues can be evaluated by Lucas's theorem on any residue of the upper argument modulo \(\ell^h>m\). For an \(\ell\)-adic integer this follows from the ordinary binomial theorem and Frobenius, since any two nonnegative lifts differing by \(\ell^h\) give the same series through degree \(m\). The coefficients of the monic root are \(\ell\)-integral because \(b\) is a unit and the root with constant coefficient one is unique over the formal power-series ring.

Translation by \(p\) carries the negative Laurent tail to another negative Laurent tail. Consequently \(Q_{k,b}(p)\) is the coefficient of \(z^k\) in
\(\prod_{i=1}^g(1+(p+i)z)^{1/b}\).
A full block of \(\ell\) factors has product \(1-z^q\) over the residue field. When \(s=1\), separate the last factor. When \(s=-1\), complete the last block and divide by its missing factor. In either case the series becomes
\[
                         (1-z^q)^t(1+vz)^e .
\]
At \(v=0\) this gives the first two cases directly.

For \(v\ne0\), use \(e=k-\ell t\) and put \(w=z/(1+vz)\). Since \(v^\ell=v\),
\[
 \frac{1-z^q}{(1+vz)^\ell}
      =(1-vw)^\ell-(1-vw)w^q=1-w^q.
\]
It remains to take the degree-\(k\) coefficient of \((1+vz)^k(1-w^q)^t\). For any series \(f\),
\[
 [z^k](1+vz)^k f\!\left(\frac{z}{1+vz}\right)
   =\sum_{i=0}^k v^{k-i}[w^i]f(w).
\]
This follows term by term from the top coefficient of \((1+vz)^{k-i}\). Since \(v^q=1\), the resulting sum is
\(v^k\sum_{j=0}^{m}(-1)^j\binom{t}{j}=v^k(-1)^m\binom{t-1}{m}\) by Pascal's identity.

## Consequences at the prime three

For \(3\nmid bk\), the condition \(bk\equiv\pm1\) is automatic. When \(4\mid k\), the sign is positive and \(v^k=1\) for every nonzero \(v\). If all ternary digits of \(m=k/2\) belong to \(\{0,2\}\), Lucas's theorem makes \(\binom{u}{m}\) zero or one modulo three for every \(u\in\mathbb Z_3\). This excludes every odd power of two. In particular,
\[
 k=16,\quad m=(22)_3,\qquad
 k=1024,\quad m=(200222)_3.
\]
When \(3\mid b\) in either of these degrees, the earlier local-prime theorem gives
\(\nu_3(Q_{k,b}(p))=-m-\nu_3(m!)<0\), since \(3\nmid k\) and \(2\mid k\). Combining the two cases establishes the claimed exclusions for every \(b\). With the maximal choice \(b=\gcd(g,J)>1\), \(\gcd(k,J/b)=1\), so the exponent is automatically odd in both degrees. [Local-prime theorem](../TerminalLocalPrimes.md)

For \(k=8,\ b=7\), the ternary digit condition need not be invoked. Here \(s=-1,\ t=19/7\equiv4\bmod9,\ m=4\), giving the three residues \(1,0,0\) as \(p\) ranges through \(0,1,2\bmod3\). As an integer check, the descending coefficients of \(7Q_{8,7}\) are
\[
 (7,1596,151886,7823592,236256279,4223738988,42714302420,
       214703779632,368875827712).
\]
Reducing them modulo three yields the same three values. The known terminal comparison then supplies the effective leading estimate in this case. [Terminal comparison](../TerminalRootSeparation.md)

For any eligible \(\ell\), the nonexceptional residues form a single multiplicative \(k\)-power coset when \(\binom{t-1}{m}\ne0\bmod\ell\), and otherwise all are zero. In particular, if \(k\) is even and two is a quadratic nonresidue, a square nonexceptional coefficient and a zero or square exceptional residue together rule out every odd power of two.

## Verification and attribution

The verification program starts from the original \(bk\) consecutive factors without grouping them. It takes their unique formal root by choosing \(u\equiv b^{-1}\pmod{\ell^h}\) with \(\ell^h>k\), exponentiating the truncated series to \(u\), and evaluating its polynomial part at every integer class by Horner's rule. It compares that calculation against the two binomial coefficients in the formula. The grid covers 1,871 eligible \((k,b,\ell)\) triples and 23,637 integer-residue tests. Separate checks include degree 1,024 and both complete ternary digit ranges. [Verification program](verify-terminal-residue.cjs) · [Recorded output](terminal-residue-check.json)

W403 supplied the terminal comparison, the polynomial-part framework, and the preceding local-prime theorems. W100 derived the ternary residue formula while investigating the \(b=7,\ k=8\) case. W100 and W403 independently extended the fractional-linear identity to all odd primes in \(bk\pm1\). The argument and finite replay apply to the terminal comparison within the ongoing W403 proof.
