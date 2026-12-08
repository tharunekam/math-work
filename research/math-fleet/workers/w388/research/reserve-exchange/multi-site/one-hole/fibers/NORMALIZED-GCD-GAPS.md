# Extremal normalized gaps and exact gcd classes

Write \(p_m\) for the \(m\)-th prime, \(P_m=\prod_{i\le m}p_i\), and \(j(R)\) for the largest cyclic spacing between consecutive units modulo \(R\), including \(j(1)=1\). Thus \(1+Y(x)=j(\prod_{p\le x}p)\). Consider the normalized arbitrary-support maximum
\[
 U_m=P_m\max_{\substack{R\ \mathrm{squarefree}\\\omega(R)=m}}\frac{j(R)}R.
\]
The maximum exists: the arbitrary-support Jacobsthal upper bound is finite for each \(m\), whereas \(R\to\infty\) makes the ratio tend to zero. There is an absolute constant \(C\) such that, for all sufficiently large \(m\),
\[
 1+Y(p_m)\ \le\ U_m\ \le\
 1+Y\left(p_m+\frac{C p_m}{\log m\,\log\log m}\right).
 \tag{1}
\]
The upper bound uses the September 2026 Jacobsthal preprint's iterated-logarithm improvement for arbitrary supports. The quadratic bound alone gives (1) with denominator \(\log m\). These are paper deductions.

## The exact observation interpretation

For \(M\mid P_n\), sites \(a\) with \(\gcd(a-b,P_n)=M\) are exactly \(a=b+Mv\) with \(\gcd(v,P_n/M)=1\). Their maximum circular spacing is \(M j(P_n/M)\), for every phase \(b\), so this is the least interval length which always contains the prescribed exact gcd class. A vector of individual forbidden residues has a common CRT representative \(b\). Write \(B_{n,m}\) for the largest such interval threshold over all exact gcds missing exactly \(m\) of the \(n\) primes. Then
\[
 \frac{B_{n,m}}{P_n/P_m}=P_m\max_{\substack{R\mid P_n\\\omega(R)=m}}\frac{j(R)}R.
\]
For fixed \(m\) this eventually equals \(U_m\) because its maximizing finite support eventually occurs in the primorial. Thus (1) compares deterministic visibility of gcd classes at arbitrary prime supports to the ordinary primorial Jacobsthal problem.

## Repair after normalizing the interval

Fix any \(R\) as above and \(F=R/P_m\ge1\). The lower bound in (1) is attained as a candidate at \(R=P_m\). Choose a covered interval of \(j(R)-1\) sites for the old rows. It contains \(d=\lceil j(R)/F\rceil-1\) consecutive sites, with \(0\le d\le j(R)-1\) and \(d\le j(R)/F\). If \(d=0\) the desired bound is immediate. Otherwise \(F< j(R)\ll m^2/(\log\log m)^2\) so \(\log F=O(\log m)\).

Let \(\delta=C_0/(\log m\log\log m)\), \(u=(1+\delta)p_m\). Retain all old rows through \(u\), and give each unused prime through \(u\) any class. At most \(\log F/\log(1+\delta)\) old primes \(q\) exceed \(u\). To see this, pair all primes of \(R\) above \(p_m\) with the missing primes from \(P_m\); each ratio is at least one, and the factors belonging to \(q>u\) are at least \(1+\delta\).

For each discarded \(q\), count sites of its old residue in the length-\(d\) interval which still avoid all the retained classes. Its progression has length \(d/q+O(1)\). If this is \(\le 2m^{1/3}\), use the trivial bound. Otherwise, pull back the prime rows through \(m^{1/1000}\) along this progression. Each supplies one prohibited class since \(q>u\). A one-dimensional interval upper sieve gives \(\ll(d/q+1)/\log m\), uniformly in the phase and in \(q\); the shortest progression in this case has logarithm comparable to \(\log m\), and the available fixed small power of \(m\) suffices. Every site still uncovered was formerly hit by at least one discarded row. Their total number is therefore at most
\[
 O\left(\frac{\log m}{\delta}(m^{1/3}+1)\right)
 +O\left(\frac{j(R)}{\delta p_m\log m}\frac{\log F}{F}\right).
\]
The elementary estimate \((\log F)/F\le1/e\) is important here. With \(p_m\sim m\log m\), the second term is
\(O\big(m/[\delta(\log m)^2(\log\log m)^2]\big)\).
For \(C_0\) sufficiently large, both terms together are smaller than the number of primes in \((u,(1+2\delta)p_m]\), which is \((1+o(1))\delta m\) by the classical quantitative prime number theorem. All primes in that reserve are free for new assignments, even if their former rows were discarded. Match the outstanding sites individually to distinct reserve primes. This covers the full \(d\)-site interval and gives \(j(R)/F\le d+1\le1+Y((1+2\delta)p_m)\). For the quadratic-only version repeat with \(\delta=C_0/\log m\).

## A finite consequence of published computations

Let \(g_m=j(P_m)\) and \(G_m=\max_{\omega(R)=m} j(R)\). Hajdu and Saradha found \(g_m=G_m\) for \(m\le23\) and the first gap \(g_{24}=234<G_{24}=236\). Hagedorn computed \(g_m\) through 49. Ziller computed \(G_m\) through 43 and supplied every balanced maximal covering in that range involving an outsider. These are the original sources for the numerical inputs.

For every nonprimorial \(m\)-element support, \(R/P_m\ge p_{m+1}/p_m\), with equality only for the exchange \(p_m\mapsto p_{m+1}\). Hence \(p_{m+1}g_m>p_m G_m\) proves that the primorial uniquely maximizes \(j(R)/R\). The published tables meet this test in 40 of the 43 ranks. At \(m=35,41,43\) the next distinct products, of ratios at least \(\min(p_{m+2}/p_m,p_{m+1}/p_{m-1})\), also exceed \(G_m/g_m\). The only possible alternative is therefore the single front exchange. It contains the prime 2, so its unit gap is even.

For any of these three exchanges to achieve the *full* \(G_m>g_m\), its sole outsider would have to cover at least two exclusive sites in the odd-coordinate covering of the maximal interval. If it covered at most one, the missing prime \(p_m\) could replace it and cover that site, contradicting \(g_m<G_m\). This is exactly Ziller's balanced condition. At \(m=35\) all eight ancillary extremizers use at least three outsiders; at \(m=41\) all four use three; at \(m=43\) both use three. Thus the front exchange never reaches \(G_m\) at these ranks. At \(m=35\) it would need gap at least 438 to compete, which equals \(G_{35}\), finishing this third exception. In total \(U_m=g_m\), uniquely for squarefree moduli, at 41 of the first 43 ranks, including every rank through 40 and rank 42.

| Rank | Sole remaining candidate support | Even gap values still able to beat the primorial |
| --- | --- | --- |
| 41 | Replace 179 by 181 | 558, 560, 562, 564 |
| 43 | Replace 191 by 193 | 608 |

No equality tie is arithmetically possible in these two rows. The accompanying arithmetic replayer verifies the products, margins, ancillary support checks and the gcd-class identity directly on all 112 strata of the 7-, 11- and 13-primorials. It uses the published extremal tables as inputs. It does not rerun their original high-dimensional searches.

Sources: L. Hajdu and N. Saradha, *Disproof of a conjecture of Jacobsthal*, https://math.unideb.hu/sites/default/files/inline-files/jacobsrevsaradha.pdf; T. R. Hagedorn, *Computation of Jacobsthal's function h(n) for n<50*, Table 1, https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf; M. Ziller, *New computational results on a conjecture of Jacobsthal*, Table 2 and ancillary remainders, https://arxiv.org/abs/1903.11973 and https://arxiv.org/src/1903.11973v2/anc/remainders_c.txt. For the analytic arbitrary-support input see *A quadratic bound for Jacobsthal's function*, Theorem 1.1, https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf. The standard identification of \(j(P(x))-1\) with \(Y(x)\) appears in Ford, Green, Konyagin, Maynard and Tao, *Large gaps between consecutive prime numbers*, equation (1.3).
