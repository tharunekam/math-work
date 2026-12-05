# Positive density with a prescribed sole Catalan row in any finite prefix

Fix integers \(1\le m\le T\). There is a constant \(c_{m,T}>0\) such that every sufficiently large interval \([X/2,X]\) contains at least \(c_{m,T}X\) integers with **exactly one** registered representation using a Catalan index at most \(T\). Its Catalan index is \(m\). Further representations with index \(t>T\) are unrestricted. In particular, for every \(m\), integers whose least Catalan index equals \(m\) have positive lower natural density. This is an unconditional written theorem about the original representation function. Its proof has been checked independently within the fleet and has no Lean certificate yet.

Let \(S=\{C_1,\ldots,C_T\}\) and fix \(h_0=F_{a_0}+C_m\) for an index \(a_0\ge2\). The [prime-pair sieve and finite-field estimates](EVERY-CATALAN-INDEX.md) are used with two changes. First we reduce an unweighted density at a slightly stronger normalization. Second we let the designated Fibonacci value grow with \(X\).

## A coprime progression with small surviving mass

Start with a parity class on which \(R-h_0\) is odd. For a current progression \(R\bmod M\), define
\[
 \sigma_M=\sum_{c\in S}\mathbb E_s{\bf1}_{(R-F_s-c,M)=1}.
\]
This is a finite-period average. For all large primes \(q\), the shifted residues \(F_s+c\) miss at least \(\alpha q\) classes for some fixed \(0<\alpha<1\). The simultaneous discriminant estimate in the preceding proof gives this property. The splitting-prime argument below also suffices.

Put \(\delta=(1-\alpha/2)/(1-\alpha)-1>0\). Choose an integer \(k\ge2\) so large that \(b=k/(k-1)<1+\delta\). For any prescribed \(\eta>0\) one can reach
\[
 B_M=\big(M/\varphi(M)\big)^b\sigma_M<\eta,\qquad (R-h_0,M)=1.
\]
While \(B_M\ge\eta\), process sufficiently large primes \(q\) in increasing order with \(P(q)>(\log q)^{b+2}\), where \(P(q)\) is the least positive Fibonacci-pair period. As in the preceding proof, their reciprocal sum diverges. The surviving mass satisfies \(\sigma_M\gg\eta/(\log q)^b\) by Mertens' bound. The unconditional mass with \(F_s+c\equiv h_0\bmod q\) is at most \(4T/P(q)\) by Cassini. Thus the forbidden target residue \(h_0\) carries at most \(\alpha/2\) of the normalized surviving mass once \(q\) is sufficiently large, uniformly in all earlier choices. Among the available residues choose one with normalized surviving mass \(\mu\ge(1+\delta)/q\). On adjoining it to the CRT progression,
\[
 B_{Mq}/B_M=(1-1/q)^{-b}(1-\mu)
 \le 1-(1+\delta-b)/(2q)
\]
for all sufficiently large \(q\). The divergent reciprocal sum forces termination. A zero surviving mass terminates immediately. Fix the resulting progression from now on.

## Uniform moments for a moving designated shift

For \(Y\asymp\log X\), a fixed \(c\in S\) and any integer \(h=O(X)\), form \(d_s=h-F_s-c\) for \(2\le s\le Y\). At \(d_s=0\) assign weight zero for the purpose of counting other representations. Else let \(w(s;h,c)=\prod_{q>2,\ q\mid d_s}(1+1/(q-2))\). Uniformly in \(h\),
\[
 \frac1Y\sum_{2\le s\le Y} w(s;h,c)^k \ll_{k,S}1 .
\]
The proof in Section 2 of the preceding note uses only two properties of \(d_s\). Its nonzero values have \(\log(2+|d_s|)=O(Y)\), uniformly here, and \(q\mid d_s\) occurs at most \(4(Y/P(q)+1)\) times, independently of \(h-c\bmod q\). For arbitrary fixed \(k\), the same largest-prime telescoping bound applies with a constant depending on \(k\), since \((1+1/(q-2))^k-1\ll_k1/q\). Primes exceeding \(Y^2\) change the product by at most \(1+O_k(1/(Y\log Y))\). The remaining product is at most a fixed power of \(\log Y\). These bounds are uniform after the zero terms have been omitted.

## Varying the registered witness

Let \(P_M\) be any Fibonacci-pair period modulo \(M\). In the range \(X^{1/4}\le F_a\le X^{1/2}\) there are \(\gg_M\log X\) indices \(a\equiv a_0\bmod P_M\). For each such \(a\) let \(h=F_a+C_m\), and take primes \(p\in[X/2,3X/4]\) in the fixed unit class \(R-h_0\bmod M\). Then \(n=p+h\) belongs to \([X/2,X]\) for large \(X\), in the class \(R\bmod M\). The same prime interval and class work for every \(a\) and contain \(\gg X/(\varphi(M)\log X)\) primes. For all large \(X\), the adjacent gaps at \(F_a\) exceed the fixed spread of \(S\), so the only identity \(h=F_s+c\) for \(c\in S\) is \(s=a,\ c=C_m\).

Use the uniform two-prime estimate from the preceding proof to upper bound the proportion of these primes for which \(n\) also has another prefix witness. In the \(O(\log X)\) eligible Fibonacci indices take a uniform cutoff \(Y=(\log X)/\log\phi+O_S(1)\) large enough to include them all. The other equal-shift term has already been deleted. For nonunit forbidden residuals there are only \(O_{M,T}(Y)\) prime-equality possibilities. For primes below the sieve cutoff the cost is also negligible, uniformly in \(a\). The remaining upper bound is at most an absolute constant times
\[
 \frac M{\varphi(M)}\,\frac1Y
 \sum_{c\in S,\ 2\le s\le Y}
 {\bf1}_{(R-F_s-c,M)=1}\,w(s;h,c)+o_M(1).
\]
Hölder's inequality bounds this by \(C_{k,S}(M/\varphi(M))(\sigma_M+O_{M,T}(1/Y))^{1-1/k}+o_M(1)\). The error in the unweighted average follows directly by summing the periodic mask, and is independent of \(a\). Therefore the bound is \(C_{k,S}B_M^{1-1/k}+o_M(1)\). The constant \(C_{k,S}\) is independent of the chosen progression. Choose \(\eta\) sufficiently small in the first step that this proportion is below one half for all large \(X\).

Each of the \(\gg_M\log X\) indices now contributes \(\gg X/(\varphi(M)\log X)\) good integers. The sets of good integers for distinct \(a\) are disjoint: two such witnesses would both use the prefix row \(C_m\), contradicting uniqueness. Their product gives \(\gg_{m,T}X\) good integers as claimed.

## An alternative source of the needed missing residues

The greedy proof only requires a sequence of primes with divergent reciprocal sum. It does not require the missing-residue bound at every prime. One may replace Weil's estimate by the following argument. Choose an integer \(D>4T\) and a number field \(K\) containing the \(2D\)-th roots of unity and a root \(u\) of \(u^{2D}-u^D-1=0\). At any degree-one prime ideal above a rational prime \(q\) outside a fixed finite bad set, \(\alpha=u^D\) is a root of \(x^2-x-1\) in \(\mathbb F_q\). Its partner \(\beta=-\alpha^{-1}\) is also a \(D\)-th power there, since a primitive \(2D\)-th root survives reduction. Both eigenvalues then have order dividing \((q-1)/D\), so \(P(q)\le(q-1)/D\). The entire union of the \(T\) translates has at most \(T(q-1)/D<q/4\) residues, giving the required fixed omission.

These rational primes have divergent reciprocal sum. In the Euler product for \(\zeta_K(\sigma)\) as \(\sigma\downarrow1\), the log diverges by the pole at 1. Higher prime-ideal powers and prime ideals of residue degree at least two contribute a bounded amount, by comparison with \([K:\mathbb Q]\sum_q q^{-2}\). Each underlying rational prime has at most \([K:\mathbb Q]\) prime ideals above it. Thus the reciprocals of the rational primes admitting a degree-one ideal diverge. Removing the short-period primes with summable reciprocals leaves the divergence intact. This gives a second unconditional route to the local input. It also permits \(k=2\) here by taking the omission fraction, for example, at least \(3/4\), which gives \(1+\delta\ge 5/2>2\).
