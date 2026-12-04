# Primitive prime factors required by finite Fibonacci covers

Consider \(K\) translated Catalan rows. In each row take a packet of primes, assigning one residue to each prime. Assume the \(K\) packets are pairwise disjoint. A row with shift \(C_t\) uses the congruence \(F_s\equiv N-C_t\pmod q\). The result below allows the residue to be chosen freely for each prime, so it applies to every translated assignment.

Let \(S\) be a positive integer and \(0<\delta\le1\). Suppose each packet covers at least \(\delta S\) indices in an interval of \(S\) consecutive Fibonacci indices. The intervals may differ by row. Write \(Q\) for the union of the packets, \(B=\sum_{q\in Q}\log q\), and \(\varphi=(1+\sqrt5)/2\). All logarithms are natural. Set \(F_0=0,\ F_1=1\) and \(F_{s+2}=F_{s+1}+F_s\). For a prime \(q\), let \(z(q)\) be the first positive \(n\) for which \(q\mid F_n\). The exact-rank prime count and the squarefree primitive part are
\[
\omega_{\rm prim}(F_n)=\#\{q:z(q)=n\},\qquad
P_n=\prod_{z(q)=n}q.
\]
In this convention \(5\) has rank 5. Omitting primes dividing the discriminant in the definition of a primitive Lucas divisor changes only this fixed exceptional prime.

## Finite bound

Assume \(B\le \delta K S\log 2/16\). Put
\[
D=\max\{4,\lceil 16B/(\delta K)\rceil\}.
\]
There is an integer \(n\le D\) for which at least
\[
\frac{\delta K}{8(1+\log D)}
\]
distinct **selected** primes have exact rank \(n\). In particular \(\omega_{\rm prim}(F_n)\) is at least this large.

To prove the claim, write \(\pi(q)\) for the period of the Fibonacci state modulo \(q\). The transition on pairs is invertible and each state occurs once per period. At any hit \(F_s=a\pmod q\), the value \(b=F_{s+1}\) satisfies Cassini's identity \(b^2-ab-a^2=(-1)^s\pmod q\). The two possible signs give at most four values of \(b\), also a valid bound at \(q=2\). Each chosen residue thus covers at most \(4(S/\pi(q)+1)\) indices in its interval. Since \(\pi(q)\ge z(q)\), summing over the disjoint packets gives
\[
\delta K\le 4\sum_{q\in Q}\frac1{z(q)}+\frac{4|Q|}S.
\]
Now \(|Q|\le B/\log 2\). The budget assumption gives \(\sum_{q\in Q}1/z(q)\ge3\delta K/16\). The boundary term is the only dependence on the length of the prefix in this argument.

For \(q\ne2,5\), let \(\alpha,\beta\) be the roots of \(x^2-x-1\) in \(\mathbb F_{q^2}\). The formula for \(F_n\) identifies \(z(q)\) with the multiplicative order of \(\alpha/\beta\). When the polynomial splits, that order divides \(q-1\). Otherwise Frobenius exchanges the roots and raises the quotient to its inverse, so the order divides \(q+1\). The exceptional ranks are \(z(2)=3,\ z(5)=5\). Thus \(q\ge z(q)-1\) holds for every prime. It follows that
\[
\sum_{\substack{q\in Q\\ z(q)>D}}\frac1{z(q)}
\le \frac{B}{D\log(D-1)}\le\frac{\delta K}{16}
\]
since \(D\ge4\) and \(\log3>1\). Ranks at most \(D\) contribute at least \(\delta K/8\). If \(h\) is their largest multiplicity among selected primes, their contribution is at most \(h\sum_{n\le D}1/n\le h(1+\log D)\). This proves the bound.

## What happens at the proposed budget

Suppose \(\delta>0\) is fixed, \(K\to\infty\), \(B=o(KS)\), and \(B\le K^{A+o(1)}\) for a fixed \(A>1\). Then \(D\le K^{A-1+o(1)}\), and the displayed bound gives distinct ranks tending to infinity along a subsequence with
\[
\omega_{\rm prim}(F_n)\ge n^{1/(A-1)-o(1)}.
\]
Indeed the multiplicity is at least \(K^{1-o(1)}\), whereas each fixed \(F_n\) has only finitely many prime factors. Equivalently, for every positive \(\varepsilon\) the exponent on the right can be replaced by \(1/(A-1)-\varepsilon\) for all sufficiently large members of this subsequence.

In particular, if \(S\asymp T\), \(K=T^{2/5+o(1)}\) and \(B=o(T)\), take \(A=5/2\). The necessary primitive-factor exponent is \(2/3-o(1)\). A construction that selects only a bounded or polylogarithmic number of primes per rank across all packets fails this test even on finite prefixes. An **upper bound alone** on the number of genuinely exceptional Catalan rows, such as \(K=O_\varepsilon(T^{2/5+\varepsilon})\), leaves open the possibility of substantially fewer rows. Also, the fixed-density hypothesis must hold for the rows being covered. Unbounded reuse of a prime across translated rows lies outside the disjoint-packet model.

## Comparison with known bounds

For \(n\ge3\), the rank inequality gives \((n-1)^{\omega_{\rm prim}(F_n)}\le P_n\le F_n\le \varphi^{n-1}\). This supplies the upper bound \((n-1)\log\varphi/\log(n-1)\), compatible with the required exponent \(2/3-o(1)\). Carmichael's result gives existence of a primitive factor for \(n>12\). Stewart's theorem gives a lower bound on the greatest prime factor of \(F_n\). Neither result supplies a uniform upper bound on the *number* of primitive factors with exponent below \(2/3\). I found no such upper bound in the primary literature reviewed. The multiplicity requirement therefore obstructs the indicated restricted constructions and leaves existence of unrestricted finite packets open. [Carmichael](https://doi.org/10.2307/1967797) · [Stewart](https://doi.org/10.1007/s11511-013-0105-y)

The finite interval capacity estimate extends the earlier period-counting argument by locating a single rank with many distinct selected primes. [Earlier disjoint-packet argument](https://github.com/tharunekam/math-work/blob/c3d97799d5c87d7d6ac4bcd530b548fcaf53774b/research/math-fleet/workers/w39/runs/20261204T2006Z-oeis-a154404/theory/disjoint-packet-obstruction.md)
