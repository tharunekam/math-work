# Independent audit of the \(q^9p^4r^4\) exclusion

**Verdict.** The proof excludes \(n=q^9p^4r^4\), \(q<p<r\), for every odd \(k\ge3\) in \(k\sigma(n)=(k+1)n+k-1\). I found no gap. I used the previously reviewed Euler component inequality and pair-gap theorem as inputs. The proof for large \(q\) works as written. A separate calculation tests a larger set of 4,146 quartics for small \(q\) and finds no positive integer solution with \(r>p\).

The reviewed manuscript has SHA-256 `65aa0861e02203b6d89fb14c35536649602b8b62f5057c413f1d1971b34761c3`. Its original verification program has SHA-256 `0d8ed809b1fc0d085a0263b6f3831b79b9d65af577820e4d7ac54e617ef0eed9`.

## Signs, congruences, and bounds on the primes

Write \(N=k+1,\ h=q-N,\ A=N(q-1),\ B=kq,\ \ell=hp-A\). Since all three primes exceed odd \(k\), \(h\ge1\) is odd. The pair-gap theorem for \(p,q\) gives \(\ell=pq-N(p+q-1)>0\), and \(\ell\) is odd. The Euler component inequality gives the positive integer \(g=B\sigma(p^4r^4)-Ap^4r^4<2Np^4r^4/q^9\). The product of the two infinite geometric factors exceeds \(\sigma(p^4r^4)/(p^4r^4)\), so \(d=Bpr-A(p-1)(r-1)>0\), again odd. Moreover \(\ell r=A(p-1)-d\). This gives \(\ell<A\), \(p=(A+\ell)/h<2A<2q^2\), and \(r<q^2p/\ell\). For \(q\equiv-1\bmod3\), \(\sigma(q^9)\equiv0\) but \(Nn+k-1\equiv-2\bmod3\). Combined with the Euler-prime congruence \(q\equiv1\bmod4\), this proves \(q\equiv1\bmod12\) and \(q\ge13\).

Clearing the geometric sums gives the manuscript's \(d=Br/p^4+R\). The numerator of \(p^4r^4R\) is \(B(p^5-1)+g(p-1)(r-1)>0\). The upper bound on \(g\), together with \(B<q^2\), gives \(R<q^2p/r^4+2pr/q^8<1/q+8/q^2\). At the smallest allowed \(q\) this is \(21/169<1/8\). Hence \(Br/p^4>7/8\). Combining this fact with \(r<q^2p/\ell\) yields all four bounds in (1), including \(7\ell p^3<8q^4\).

The manuscript's \(G\) is an integer and \(Gr^4=B\sigma(p^4)+g(r-1)>0\). The first term on the right, after division by \(r^4\), is less than \((5/4)(8/7)^4/q^2<1/50\), using \(p/r<8/(7q)\). The second term is less than \(2p^4r/q^8\). Thus \(100p^4r>49q^8\), and \(r<q^2p\) gives \(100p^5>49q^6\) and \(p>(4/5)q^{6/5}\). Taking powers \(3/8,5/8\) of the two lower bounds for \(pr\) cancels \(p\) and leaves exponent \(17/4\) on \(q\). The coefficient exceeds \(3/5\). Finally \(\ell<Ap/r\) implies \(hp=A+\ell<(11/10)q^2\), since \(1+8/(7\cdot13)<11/10\).

## The integer contradiction

The independent script checks five polynomial identities by exact expansion. These include the decomposition of \(E=h^2-(p+2)\ell d\) and identity (3). Since \(\ell<hp\), the second summand of (3) alone exceeds \((h\ell/p)(1-3/p^2+2/p^3)>(9/10)h\ell/p\).

In the upper bound for \((p+2)\ell R/(h\ell/p)\), the first summand is below \((6/5)(8/7)^4q^{-3}<3q^{-3}\). The second is below \((12/5)(8/7)^{4/3}q^{-2/3}<3q^{-2/3}\). For \(q\ge1024\), the sum is below \(9/10\), so \(E>0\).

For the reverse inequality, \(3h^2/p^2<3(11/10)^2(5/4)^4q^{-4/5}<9q^{-4/5}\). The bounds on \(hp,\ell\) and \(pr\) give \(h\ell/p<(11/6)q^{-1/4}\), with multiplier \(11/5\) in (3) because \((p-1)(p+2)/p^2<11/10\). Finally \(Bd(p+2)/p^4<(6/5)((q/p)^6+q^2/p^3)<7q^{-6/5}\), using \(p>(4/5)q^{6/5}\). At \(q=1024\) and above these terms sum to less than \(9/256+121/150+7/4096<1\). The integrality of \(E\) now gives the contradiction.

## Coverage below 1024

The original program includes all \(q\equiv1\bmod12\) below 1024 and all positive odd \(h\le q-4\). Its initial \(\ell\) and \(d\) are the least strictly positive representatives of their required residue classes. Its \(\ell\) loop covers every \(\ell<8q/7\), and its \(d\) ceiling \(\lfloor q^4/(\ell p^3)\rfloor+1\) covers \(d<q^4/(\ell p^3)+1/8\). Its strict inequalities agree with (1)–(2). It allows composite \(r\), applying the geometric-factor expression even to those extra bases. This still preserves every prime case. It reproduces 15 pairs, 9 tests, and zero equalities.

My independent program enumerates prime pairs \(q<p\) with \(p^3<2q^4\), allowing \(p\) beyond the paper's upper bound. Since \(\ell=h(p+q-1)-q(q-1)\) and \(0<\ell<2q<p+q-1\), the only possible \(h\) is \(\lfloor q(q-1)/(p+q-1)\rfloor+1\). I omit the paper's lower bound on \(p^5\), its sharper \(\ell\) cutoff, and both bounds on \(r\).

For each resulting triple put \(T=(k+1)q^9p^4,\ P=k\sigma(q^9p^4)\). After division by \(r^4\), the original-equation residual for prime \(r\) is

\[
T-P-P/r-P/r^2-P/r^3-(P-k+1)/r^4.
\]

It is strictly increasing for positive \(r\) and tends to \(T-P\). If \(T\le P\), it has no root. Otherwise doubling and integer bisection locate the first integer \(r>p\) where the residual is nonnegative. A direct exact evaluation there detects every possible root. All 38 Euler primes and 4,146 quartics yield zero integer roots \(r>p\). This algorithm uses no \(d\)-loop and no primality filter on \(r\).

Run `python verify.py` in this directory. SymPy 1.14.0 checks the polynomial identities. The comparisons and complete quartic checks use Python integers and exact rational numbers. This is a handwritten proof audit with an executable finite verification.
