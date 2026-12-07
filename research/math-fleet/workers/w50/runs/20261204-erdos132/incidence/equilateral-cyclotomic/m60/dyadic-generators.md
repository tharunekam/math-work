# Unit-circle dyadic elements of Q(ζ₆₀)

Take \(K=\mathbb Q(\zeta_{60})\) with its usual complex embedding. Write \(i=\zeta_{60}^{15}\), \(s=\sqrt3=\zeta_{60}^{5}+\zeta_{60}^{-5}\) and \(r=\sqrt5=1+2(\zeta_{60}^{12}+\zeta_{60}^{-12})\). An explicit primitive generator is
\[
  g=\frac{(1+i)(r+i s)}{4},\qquad
  g\overline g=1,\qquad
  g^2=i\,\frac{1+\sqrt{-15}}4 .
\]
Both equalities follow by multiplication, using \(\sqrt{-15}=irs\). Thus \(g^4+g^{-4}=7/4\), so \(4g^8-7g^4+4=0\). All denominators are supported over two.

In \(L=\mathbb Q(\sqrt{-15})\), the integer \(w=(1+\sqrt{-15})/2\) has \(w+\bar w=1\) and \(w\bar w=4\); the two conjugate ideals are relatively prime. The integer ring is \(\mathbb Z[w]\), and its defining polynomial \(X^2-X+4\) modulo two has two distinct roots. Thus two splits into conjugate prime ideals of \(L\), and \(w/2\) has normalized additive valuations \(+1,-1\) at them. All its other finite valuations vanish.

In \(K\) there are exactly two primes above two, with ramification index two and residue degree four: the prime-to-two part of the conductor is fifteen, \(2\) has order four modulo fifteen, and the 4th roots supply the ramification index two. The primes therefore lie one above each of the two primes in \(L\). As \(i\) is an everywhere-unit and \(g^2=iw/2\), the normalized valuations of \(g\) in \(K\) are exactly \(+1,-1\). In particular odd dyadic valuations occur.

If \(z\in K^\times\) has support only above two and \(z\bar z=1\), its dyadic valuations are \(j,-j\) for some integer \(j\). Then \(z/g^j\) is an algebraic unit. Every complex embedding of \(K\) commutes with conjugation, hence all conjugates of this quotient have absolute value one. Kronecker's theorem gives a root of unity, and the roots of unity in \(K\) form \(\mu_{60}\). Conversely, all \(\zeta_{60}^a g^j\) satisfy these conditions. Therefore the complete group is the direct product \(\mu_{60}\times\langle g\rangle\). Its square exponents give the prior generator up to torsion; its odd exponents form one genuinely additional coset.

The adjacent exact script carries out independent multiplication in \(\mathbb Z[X]/\Phi_{60}(X)\), checking the displayed square, norm and polynomial and returning power-basis coordinates. Its JSON output certifies the finite identities. The valuation and Kronecker steps above are the number-theoretic proof of completeness.
