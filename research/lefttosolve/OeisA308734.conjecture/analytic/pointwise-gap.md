# The missing pointwise estimate

On the primitive class \(n\equiv7\bmod8\) in \(X\le n<2X\), let \(H_X(n)\) count exponent quadruples with smooth offset \(s\le X/2\) for which \(n-s\) is a binary norm. Write \(L=\log X\). An explicit sufficient condition for eventual positivity would be positive local centers \(\mu_X(n)\ge cL^{1+\epsilon}\) and a constant \(C\) such that for \(k=\lceil2L/(\epsilon\log L)\rceil\),

\[
X^{-1}\sum_{\substack{X\le n<2X\\n\equiv7\ (8)}}(1-H_X(n)/\mu_X(n))_+^{2k}
\ \le\left(Ck/(cL^{1+\epsilon})\right)^k .
\]

Each exceptional input contributes one to the unnormalized sum. The logarithm of its upper bound is at most \(-L+o(L)\), so the number of exceptions would be zero for sufficiently large \(X\). The estimate itself is unproved. A full proof by this method must also handle the other primitive classes and bridge all inputs below a proved effective threshold, or eliminate every finite exception independently.

Local arithmetic matters. In each of the three admitted shapes \(s=u9^b+v25^d\) we have \(s\equiv1\bmod3\) for \(b\ge1\). There is one pair modulo 3 with binary norm zero and four for each other norm. Applying the elementary disk count to classes modulo 24 shows that the weighted first-moment constants on the three target residues modulo 3 have ratio \(1:4:4\), with the 1 for \(n\equiv1\bmod3\).

Radomskii's moment theorem yields a positive proportion. Matomäki and Radziwiłł prove estimates in almost all consecutive short intervals. Freiberg, Kurlberg and Rosenzweig's Conjecture 1.1 concerns fixed tuples; their conditional Theorem 1.2 averages shifts over dilates of convex regions and has fixed interval intensity. These results supply no growing-order lower-tail estimate on prescribed exponential shifts. Even fixed-shift pair asymptotics alone would give no such bounds. The offset geometry also rules out embedding arbitrarily long arithmetic progressions into the scan: Jarden and Narkiewicz's Lemma 4 for \(\mathbb Z[1/30]\) bounds the length of every progression contained in the sums of two units. [Radomskii](https://arxiv.org/abs/2609.38207) [Matomäki–Radziwiłł](https://arxiv.org/abs/2007.04290) [Freiberg–Kurlberg–Rosenzweig](https://arxiv.org/abs/1701.01157) [Jarden–Narkiewicz](https://www.tau.ac.il/~jarden/Articles/paper86.pdf)

## The signed divisor sum for an individual input

Take positive \(B,D\) with \(9^B,25^D\le X/16\) and with \(3\mid D\). For \(1\le b\le B\), \(1\le d\le D\) consider the three shapes \((u,v)=(1,1),(4,1),(1,4)\), counting multiplicity. Set \(\lambda=1\) in the first shape and \(\lambda=2\) otherwise. Then \(M=(n-u9^b-v25^d)/\lambda\) is positive, odd and \(1\bmod4\). If any \(M\) is square, the target holds. Otherwise Jacobi's binary-squares divisor formula and \(j\leftrightarrow M/j\) give

\[
\sum_{b,d,u,v}r_2(M)=8\sum_{j\le\sqrt{2X}}\chi_4(j)C_j(n),
\qquad C_j(n)=\#\{(b,d,u,v):j\mid M,\ j^2<M\}.
\]

Here \(r_2\) counts signed, ordered pairs. Since \(\chi_4(M)=1\), both divisors of a pair have the same character. Multiplication by \(\lambda=1,2\) preserves binary-norm representability, so strict positivity of the signed sum suffices.

For sufficiently large \(X\), the three terms \(j=1,3,9\) contribute exactly \(K=3BD\) if \(n\not\equiv1\bmod3\), and \(K/3\) otherwise. Indeed \(9^b=0\bmod9\), and \(v25^d\) takes the values \(1,4,7\bmod9\) equally often. The other divisors form a signed tail extending to \(\sqrt{2X}\). No uniform lower bound preventing this tail from cancelling the local contribution has been established.

An ordinary absolute-remainder sieve cannot reach polynomial levels with the local model \(K/p\). For every \(p\in[X^{\theta/2},X^\theta]\), \(K/p<1/2\), so the number of hits, an integer, differs from \(K/p\) by at least \(K/p\). The reciprocal sum over \(p\equiv3\bmod4\) in that range tends to \((\log2)/2\). Thus the sum of absolute errors exceeds a constant multiple of \(K\), larger than the natural sifted scale \(K/\sqrt{\log X}\). The same conclusion holds for any density model \(K g_n(p)\) over a range with \(K g_n(p)<1/2\) and \(\sum g_n(p)\gg1\). Signed cancellation over moduli, or a different arithmetic input, would be needed.

## Size of the residual

For \(\delta=10^{-6}\) and any sufficiently large \(X\), at least 99% of \(n\equiv7\bmod8\) in \([X,2X]\) lie at distance \(\ge\delta X\) from every admissible smooth offset \(s\le2X\). In each of the three shapes quantize a term smaller than \(\delta X\) to zero and leave the other terms unchanged. The possible first coordinates in \([\delta X,2X]\), together with zero, number at most nine, since their common ratio is 9. The analogous second coordinates number at most seven, since their common ratio is 25. Thus at most 189 centers cover every offset within \(2\delta X\). Inputs within \(\delta X\) of an offset belong to the intervals of radius \(3\delta X\) about these centers. In the residue class 7 modulo 8 these intervals contain at most \(1134\delta X/8+O(189)\) integers, compared with \(X/8+O(1)\) total. For the remaining inputs even an adaptive choice of exponents leaves a residual at least \(\delta X\); the divisor cutoff stays of order \(\sqrt X\).

