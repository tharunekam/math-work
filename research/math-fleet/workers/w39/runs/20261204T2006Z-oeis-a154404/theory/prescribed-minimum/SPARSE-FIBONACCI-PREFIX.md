# Almost all integers exclude every slowly growing prefix of Fibonacci indices

Let \(B(X)=\#\{v\le X:v=p+C_t,\ p\text{ an odd prime},\ t\ge1\}\). Then
\[
 B(X)\ll X/\sqrt{\log\log X}.
\]
Consequently the number of \(n\le X\) admitting a Hou–Zeng representation with \(2\le s\le K\) is \(O(KX/\sqrt{\log\log X})\). In particular, for \(K(X)=o(\sqrt{\log\log X})\), a density-one set of integers has no representation using those Fibonacci indices. The assertion applies also to integers that have representations using larger indices.

The two sides of the problem behave differently. Every fixed Catalan index is the sole represented row in a prescribed finite prefix on a [positive lower-density set](POSITIVE-DENSITY.md). Taking away the density-zero set with small Fibonacci indices preserves positive lower density. Thus for each \(m\le T\) and any \(K(X)=o(\sqrt{\log\log X})\), a positive fraction in every sufficiently high dyadic interval has exactly one witness with \(t\le T\), at \(t=m\), and **every** representation there has \(s>K(X)\).

## Uniform counting argument

Every admissible Catalan index through \(X\) is at most \(Y=\lceil 2+\log X/\log 2\rceil\), since consecutive positive-index Catalans grow by at least a factor of two. Fix an odd prime \(q\). With \(A_t=\binom{2t}{t}\), the identity \(2C_t=4A_t-A_{t+1}\) implies that \(q\nmid C_t\) requires \(q\nmid A_t\) or \(q\nmid A_{t+1}\). Kummer's carry criterion bounds the number of \(t\le Y\) with this property by
\[
 2q(Y+2)^{\gamma_q}, \qquad
 \gamma_q=\frac{\log((q+1)/2)}{\log q}.
\]
Indeed a no-carry base-\(q\) digit has at most \((q+1)/2\) options and the digit length is at most \(\lceil\log_q(Y+2)\rceil\).

Among multiples \(v\) of \(q\), a row with \(q\mid C_t\) can only use \(p=q\), giving \(O(Y)\) integers. Any other row contributes at most \(\pi(X)\ll X/\log X\) integers. Choose
\[
 Q=\exp\!\big(\tfrac14\sqrt{\log Y}\big).
\]
For \(3\le q\le Q\) one has \(1-\gamma_q=\log(2q/(q+1))/\log q\ge\log(3/2)/\log Q\). The number of represented \(v\le X\) divisible by some such \(q\) is at most
\[
 O\!\left(QY+XQ^2\exp\{-\log(3/2)\log Y/\log Q\}\right)
 =o\big(X/\sqrt{\log Y}\big).
\]
The implicit constants here are uniform in the primes. The exponent from \(Q^2\) is \(\sqrt{\log Y}/2\), smaller than \(4\log(3/2)\sqrt{\log Y}\).

It remains to count positive integers \(v\le X\) with no such prime factor. Put \(W=\prod_{3\le q\le Q}q\) over the odd primes. An exact count by complete residue intervals gives at most \(X\varphi(W)/W+W\). The harmonic sum up to \(Q\) and the elementary Euler product bound give \(\varphi(W)/W\ll1/\log Q\). Also \(\log W\le Q\log Q=o(\log X)\). This proves the asserted bound for \(B(X)\). Finally, for each \(s\), translating by \(F_s\) gives at most \(B(X)\) representations counted as distinct target integers. Summing this bound over \(s\le K\) proves the claims. This is a written argument outside Lean.
