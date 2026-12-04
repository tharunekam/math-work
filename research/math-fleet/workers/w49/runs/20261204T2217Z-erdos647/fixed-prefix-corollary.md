# Late failures among endpoints passing actual finite divisor budgets

Fix distinct positive shifts \(d_1,\ldots,d_h\), with fixed positive integer budgets \(B_1,\ldots,B_h\). Put \(L=\sum_i\lfloor\log_2 B_i\rfloor\). As \(X\to\infty\), uniformly in \(1\le T\le2X\), the number of integers \(X<n\le2X\) with \(\tau(n-d_i)\le B_i\) for every \(i\) and \(\tau(n-k)>k+2\) for some \(T<k<n\) is
\[
  \ll_{d,B}\frac{X(1+\log\log X)^L}{T(\log X)^{h-3}}.
\]
In particular the result applies to **all actual first \(h\) budgets** by taking \(d_i=i\) and \(B_i=i+2\). Constants are allowed to depend on this fixed \(h\). This count makes no assertion about the relative frequency of late failures inside the finite-prefix population.

Use the quadruple divisor bound and the elementary progression sieve proved in [the companion note](conditioned-tail.md). Choose \(D_0>\max(2h,d_1,\ldots,d_h)\) and \(z=X^{1/[16(L+6)]}\). In the progression \(n=k+qj\), with \(q=abc\le(2X)^{3/4}\), the set of primes \(p\in(D_0,z]\), \(p\nmid q\), hitting any forbidden residue has size at most \(L\). Indeed each \(n-d_i\) is positive for large \(X\) and satisfies \(2^{\omega(n-d_i)}\le\tau(n-d_i)\). Let \(e\) be the squarefree product of these exceptional primes, with the empty product allowed. It has at most \(L\) prime factors, is coprime to \(q\), and obeys \(e\le z^L\).

There are \(h^{\omega(e)}\) CRT choices for the residues of \(j\) at the primes dividing \(e\). For each choice the endpoints in this class lie in one progression modulo \(qe\). In this progression all eligible primes up to \(z\) outside \(qe\) are avoided, because \(e\) was the product of *all* exceptional primes coprime to \(q\). Formula (2) of the companion note bounds the count in each such class by
\[
  C\frac{X}{qe(\log z)^h}\left(\frac{qe}{\varphi(qe)}\right)^h+O(z^6).
\]
Formula (2) holds for any interval and any eligible progression modulus with the same forbidden residue count. Its proof uses no bound on that modulus. We apply it here before summing the progression errors over \(q,e\).

Write \(F(t)=(t/\varphi(t))^h\). The extra main-term factor from summing over \(e\) is at most
\[
 \sum_{r=0}^L\frac{1}{r!}
 \left(h\sum_{p\le z}\frac{F(p)}p\right)^r
 \ll_{h,L}(1+\log\log X)^L .
\]
Indeed \(F(p)=1+O_h(1/p)\), and \(\sum_{p\le z}1/p\ll1+\log\log z\). For the latter bound take \(s=1+1/\log z\). Then \(\sum_{p\le z}1/p\le \mathrm e\sum_p p^{-s}\le\mathrm e\log\zeta(s)\le\mathrm e\log(1+\log z)\), by the Euler product and integral comparison.

The total error per triple \(a,b,c\) is \(O_{h,L}(z^{L+6})\), since there are at most \(z^L\) choices for \(e\), each with at most \(h^L\) CRT choices. Over all triples this is \(O_{h,L}(X^{13/16}(1+\log X)^2)\). Summing the main terms as in the companion note gives, uniformly in \(k\), an upper bound \(O_{d,B}(X(1+\log\log X)^L(\log X)^{3-h})\) for the corresponding second moment. Multiplication by \((k+2)^{-2}\) and summation over \(k>T\) prove the assertion.

With only a prescribed small alphabet of prime factors this proof would be insufficient. The second moment bounds the actual divisor count at the later shift, including all prime factors. The finite alphabet is used only in the deductions from the preliminary budgets.
