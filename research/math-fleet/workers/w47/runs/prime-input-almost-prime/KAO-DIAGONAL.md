# Equal Fibonacci indices and four-almost-prime residuals

For every integer \(h\ge 0\), put \(k=24h+7\), \(F=F_k\), and \(D=F^2+F-2\). For all sufficiently large \(X\), at least \(c_kX/(\log X)^2\) primes \(m\in(X,2X]\) have an odd positive residual \(r\) satisfying

\[
(m-1)^2<r<m^2,\qquad r+F_k+F_k^2=m^2+2,\qquad \Omega(r)\le4.
\]

Here \(c_k>0\), the threshold for \(X\) may depend on \(k\), and \(\Omega\) counts prime factors with multiplicity. In particular, the prime roots and the common Fibonacci index can grow simultaneously. Fixing each successively larger index first permits a successively larger qualifying root.

## Arithmetic of the shift

The Fibonacci addition formula and \((F_{23},F_{24})=(28657,46368)\equiv(1,0)\pmod 6\) give \(F_{n+24}\equiv F_n\pmod6\). Hence \(F\equiv F_7=13\equiv1\pmod6\). If \(F=6t+1\), then \(D=18t(2t+1)\). Since \(F\ge13\), we have \(F^2<D<(F+1)^2\). Thus \(X^2-D\) is an irreducible monic quadratic over the integers.

For every prime \(\ell\), there is a nonzero class \(a\pmod\ell\) for which \(a^2-D\ne0\pmod\ell\). The class \(1\) works if \(D\not\equiv1\pmod\ell\), which covers \(2,3\). In the remaining case \(\ell\ge5\), the class \(2\) gives \(4-D\equiv3\pmod\ell\). Conversely, for odd Fibonacci values with \(F\equiv0,2\pmod3\), one has \(D\equiv1\pmod3\). Thus \(3\mid m^2-D\) for every prime \(m>3\). Among odd \(F>2\), the admissible diagonal shifts are precisely those with \(F\equiv1\pmod6\).

## Published sieve input

Apply P.-H. Kao, *Almost-prime polynomials with prime arguments*, Theorem 1 and Table 1, to \(X^2-D\). Degree two has \(r(2)=4\). The hypothesis counts unit residue classes on which the polynomial vanishes, and asks that they do not exhaust all \(\ell-1\) units. The preceding explicit classes verify this condition. The conclusion on prime inputs in a dyadic interval gives the claimed count. Write \(r=m^2-D\). For \(m>D+2\), one has \(0<D<2m-1\), so \((m-1)^2<r<m^2\). Parity follows from \(D\) being even and \(m>2\). Substituting the definition of \(D\) gives the exact Fibonacci identity. [Kao, Theorem 1, Table 1 and the definition of Ω](https://arxiv.org/pdf/1606.03505)

`DiagonalAlmostPrimes.lean` proves the elementary shift, local admissibility and the unbounded-index representation under the explicitly quantified qualitative degree-two sieve input `PrimeInputSieve`. The analytic theorem and its dyadic bound are supplied by Kao's paper. A prime residual would require \(\Omega(r)=1\). The question whether every prime root admits an original prime witness remains open.
