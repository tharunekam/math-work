# How many integers are an odd prime plus a Catalan number?

Let \(B(X)\) count the positive \(v\le X\) of the form \(p+C_t\) with \(p\) an odd prime and \(t\ge 1\). For large \(X\),
\[
 \frac{X}{\log\log X}\ll B(X)\ll
 X\frac{\log\log\log X}{\log\log X}.
\]
In particular \(B(X)=X/(\log\log X)^{1+o(1)}\). The constants are absolute. These are written estimates. The proof gives no unrepresented integer for the full Hou–Zeng conjecture, in which a Fibonacci value is also available.

## The upper bound

Put \(Y=\lceil2+\log X/\log2\rceil\) and \(u=\log Y\). Every admissible \(t\) is at most \(Y\), since consecutive positive Catalans at least double. Write \(A_t=\binom{2t}{t}\). The identity \(2C_t=4A_t-A_{t+1}\) implies that for an odd prime \(q\), \(q\nmid C_t\) requires \(q\nmid A_t\) or \(q\nmid A_{t+1}\). Kummer's carry criterion says that each base-\(q\) digit of an index \(j\) with \(q\nmid A_j\) is at most \((q-1)/2\).

For \(3\le q\le Y\), let \(k=\lfloor\log(Y+2)/\log q\rfloor\). Partition the indices \(0\le j\le Y+1\) into complete blocks of length \(q^k\) and at most one incomplete block. Each block contributes at most \(((q+1)/2)^k\) indices with no low-digit carry. As \(q^k\le Y+2\), the number of blocks is at most \(2(Y+2)/q^k\). The number of possible \(t\) with \(q\nmid C_t\) is therefore
\[
 \ll Y \big((q+1)/(2q)\big)^k
 \ll Y\exp(-c u/\log q),\qquad c=\log(3/2).
\]
The implicit constants have no factor of \(q\).

Among multiples \(v\) of \(q\), a row with \(q\mid C_t\) can only use \(p=q\), producing at most \(Y\) integers. Every other row requires the unit class \(p\equiv-C_t\bmod q\). The Brun–Titchmarsh inequality gives at most \(O(X/(q\log X))\) such primes uniformly for \(q\le Y\). Choose \(Q=\exp(u/(D\log u))\), for an absolute \(D\) with \(cD>3\). Summing over \(3\le q\le Q\) bounds the represented integers having a small odd prime factor by
\[
 \ll QY + X e^{-cu/\log Q}\sum_{q\le Q}q^{-1}
 \ll QY + X u^{-cD}(1+\log Q).
\]
Even the elementary bound on the reciprocal sum suffices. For the rest, let \(W\) be the product of the odd primes up to \(Q\). Complete intervals modulo \(W\) bound their count by \(X\varphi(W)/W+W\). The finite Euler product includes the harmonic sum to \(Q\), giving \(\varphi(W)/W\ll 1/\log Q\). Since \(\log W\le Q\log Q=o(\log X)\), the total is \(O(X\log u/u)\). The proof also applies to any translate when counting distinct targets.

## The lower bound

Take \(1\le t\le L=\lfloor\log X/(4\log4)\rfloor\). Then \(C_t\le4^t\le X^{1/4}\), the shifts are distinct, and \(L\asymp\log X\). Count odd primes \(X/2\le p\le 3X/4\). Every \(p+C_t\) belongs to \([X/2,X]\) for sufficiently large \(X\). If \(r(v)\) counts these representations, the ordinary prime number theorem yields \(\sum_v r(v)\gg L X/\log X\gg X\).

For two distinct rows \(t,j\), put \(d=C_t-C_j\). Equal targets require \(p\) and \(p+d\) both prime. Odd \(d\) gives no contribution here. For nonzero even \(|d|\le X^{1/4}\) the two-prime upper-bound sieve gives at most
\[
 \frac{CX}{(\log X)^2}\prod_{\substack{q>2\\q\mid d}}\left(1+\frac{1}{q-2}\right)
 \ll \frac{X\log\log X}{(\log X)^2},
\]
with an absolute constant. For the final inequality, each local factor equals \((1-1/q)^{-1}(1+1/(q(q-2)))\). The second factors have bounded total product. The first factors at primes \(q\le\log X\) contribute \(O(\log\log X)\) by Mertens' product theorem. For \(q>\log X\) there are at most \(\log|d|/\log\log X\) factors, hence their product remains bounded. The uniform two-prime sieve used here follows from [Montgomery–Vaughan, Corollary 1](https://doi.org/10.1112/S0025579300004708) by deleting the two forbidden residues away from \(2d\), as in the [finite-prefix argument](EVERY-CATALAN-INDEX.md). The same paper's Theorem 2 supplies Brun–Titchmarsh above.

The diagonal contributes \(O(X)\). Thus \(\sum_v r(v)^2\ll X+L^2 X\log\log X/(\log X)^2\ll X\log\log X\). Cauchy–Schwarz gives at least \(cX/\log\log X\) distinct represented integers in the dyadic interval itself.

## Consequence for the original three-term equation

At most \(K B(X)\) integers \(n\le X\) have any registered witness with Fibonacci index \(s\le K\), since each \(F_s\) translates the counted set. For \(K(X)=o(\log\log X/\log\log\log X)\) this exceptional set has density zero. Therefore, for each fixed \(1\le m\le T\), a positive proportion of every sufficiently high dyadic interval has exactly one witness with Catalan index at most \(T\), that witness uses index \(m\), and **all** witnesses use Fibonacci indices exceeding \(K(X)\). This follows by removing the exceptional set from the [positive-density theorem](POSITIVE-DENSITY.md).
