# The sharp upper limit for the error in the weighted upper-half estimate

For an integer \(r\ge3\), let \(C^*(r)\) be the least nonnegative integer \(C\) such that the following holds for all integers \(m\ge0\). Put \(N=(r+1)m\). Suppose \(A\subseteq\{1,\ldots,N\}\) and no \(a\in A\) divides a sum of \(r\) strictly larger members of \(A\), with repetitions allowed. Then
\[
(r+1)|A\cap(N/2,N]|\le rm+|A\cap(rm,N]|+C.
\]
Let \(p_i\) be the \(i\)-th prime, \(P_0=1\), \(P_k=\prod_{i=1}^k p_i\), and \(\kappa(x)=\max\{k:P_k\le x\}\). Then
\[
 C^*(r)\le (r+1)(\kappa(r)+102),\qquad
 \limsup_{r\to\infty}\frac{C^*(r)\log\log r}{r\log r}=1.
\]
The upper inequality applies at every arity allowed by the registered H1 statement. The limit concerns the unrestricted sequence of arities. This note gives a mathematical proof. The independent Lean replay on the worker branch establishes H1 with its earlier quadratic error.

## Weighted interval counting

For \(S\subseteq A\cap(N/2,N]\) write \(W(S)=r|S|+|S\cap[1,rm]|\). Since \(rm\ge N/2\), the target is \(W(A\cap(N/2,N])\le rm+C\). Any half-open real interval of length \(d\) contains at most \(d/q+1\) integers in a fixed residue class modulo \(q\). If \(S\) lies in \(c\) residue classes modulo \(q\), applying this count once to \((N/2,N]\) and once to \((N/2,rm]\) gives
\[
 W(S)\le\frac cq\left(r\frac N2+rm-\frac N2\right)+(r+1)c
 =\frac cq\frac{(r^2+2r-1)m}{2}+(r+1)c .
\]
Thus \(c/q\le 2/(r+2)\) gives \(W(S)\le rm+(r+1)c\), since the main term is at most \(rm-m/(r+2)\).

## The terminal estimates

In a nonempty current suffix \(S\) let \(a=\min S\) and \(B=S\setminus\{a\}\). An empty suffix or a singleton costs at most \(r+1\). If \(a>rm\), then \(W(S)=r|S|\le rm\). Otherwise \(a\le rm\) and we can assume \(B\) is nonempty. Its distinct residues modulo \(a\) form \(D\) with \(|D|=|B|\), because \(B\subset(a,N]\subset(a,2a)\). The \(r\)-fold sumset \(rD\) omits zero. Let its stabilizer have order \(h\) and index \(q\), so \(qh=a\). Its quotient is cyclic of order \(q\), with reduction on natural numbers given by residue modulo \(q\). Let \(c\) be the number of classes occupied by \(B\) in this quotient. Kneser's theorem gives \(rc\le q+r-2\); \(q\mid a\), and \(q\) divides no element of \(B\). The quotient proof and the attribution for the interval method are in the [upper-half manuscript](UpperHalf.md).

* When \(r+2\le q<100r\), we have \(c\le100\). If \(c=1\), then \(c/q\le2/(r+2)\). If \(c\ge2\), then \(q\ge r(c-1)+2\) and \(2q-c(r+2)\ge(c-2)(r-2)\ge0\). The weighted count for \(B\), followed by restoring \(a\), yields \(W(S)\le rm+101(r+1)\).
* When \(q\ge100r\) and \(h<100\), each class accounts for at most \(h\) distinct residues modulo \(a\). Therefore \(r(|S|-1)\le rhc\le a+(r-2)h\). The number of points of \(S\) at or below \(rm\) is at most \(rm-a+1\). Together these give \(W(S)\le rm+r+1+(r-2)h\le rm+100(r+1)\).
* When \(q\ge100r\) and \(h\ge100\), we have \(q\le N/100\), \(N-a<N/2\), and \(c/q\le 101/(100r)\). Hence
\[
 |B|\le(c/q)(N-a+q)\le \frac{5151N}{10000r}\le\frac{9N}{16r}\le\frac{rm}{r+1}.
\]
The last inequality uses \(r/(r+1)\ge3/4\). It follows that \(W(S)\le rm+r+1\).

## Each deletion consumes a distinct prime

Start with \(L=1\). Maintain the fact that all surviving elements occupy a single residue class modulo \(L\). Whenever \(2L\ge r+2\), the weighted interval count with \(c=1\) gives \(W(S)\le rm+r+1\), and the procedure stops. Otherwise apply the preceding cases. The sole remaining possibility is \(q\le r+1\), when \(rc\le 2r-1\) forces \(c=1\). Remove \(a\). All remaining points are congruent to a single nonzero residue \(b\bmod q\). Set \(L'=\operatorname{lcm}(L,q)\). They agree modulo \(L'\), preserving the invariant.

Choose a prime power \(p^e\Vert q\) such that \(p^e\nmid b\). It exists because \(q\nmid b\). The old minimum \(a\) is divisible by \(p^e\), and all later points are not. Before deletion those points and \(a\) were congruent modulo \(L\). Thus \(p^e\nmid L\), so the exponent of \(p\) increases when passing from \(L\) to \(L'\), and \(L'/L\ge p\).

This prime cannot be selected a second time. All subsequent surviving elements have one exact \(p\)-adic valuation strictly less than \(e\), as they agree modulo \(p^e\) in a class not divisible by \(p^e\). Every later modulus divides its own minimum, so none can have \(p\)-exponent at least \(e\). Meanwhile every later running modulus \(L\) is divisible by \(p^e\).

After \(j\) deletions the running modulus is at least the product of the \(j\) different selected primes, hence at least \(P_j\). If there are \(j\ge1\) deletions, immediately before the last one \(P_{j-1}\le L<(r+2)/2\le r\), so \(j\le\kappa(r)+1\). Each restored point raises \(W\) by at most \(r+1\). Adding the terminal bound \(101(r+1)\) proves the claimed upper inequality.

## A matching sequence of arities

For each \(k\), set \(L=P_k\) and choose by the Chinese remainder theorem an integer \(r_k\) in \((2L,3L]\) satisfying \(r_k\equiv-P_{i-1}\pmod{p_i}\) for each \(1\le i\le k\). Write \(r=r_k\), take \(m=1\), and take
\[
 a_i=r-L+P_{i-1},\qquad A=\{a_1,\ldots,a_k\}.
\]
These are distinct, increasing integers in \(((r+1)/2,r]\), with zero terminal count. The prime \(p_i\) divides \(a_i\), but every larger \(a_j\) is congruent to \(r\) modulo \(p_i\). A sum of \(r\) such terms is congruent to \(r^2\not\equiv0\pmod{p_i}\); \(p_i\nmid r\) follows from the defining congruence. Therefore \(A\) is admissible and \(C^*(r_k)\ge(r_k+1)k-r_k\). For all large \(k\), the next prime exceeds 3, giving \(P_k\le r_k<P_{k+1}\) and \(\kappa(r_k)=k\).

The upper bound and this sequence give \(\limsup C^*(r)/((r+1)\kappa(r))=1\). Finally \(\log P_k\sim k\log k\) by the prime number theorem, so \(\kappa(r)\sim\log r/\log\log r\). This proves the stated upper limit. [Primorials](https://mathworld.wolfram.com/Primorial.html) · [Prime number theorem](https://mathworld.wolfram.com/PrimeNumberTheorem.html)
