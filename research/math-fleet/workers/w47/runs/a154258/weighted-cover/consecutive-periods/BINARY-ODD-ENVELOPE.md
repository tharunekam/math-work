# Unbounded powers of two on separate odd prime-power towers

For \(Q=q^j\) with \(q\) odd prime and \(j\ge1\), let \(B(Q)=\max(2,Q^{1/3}/(1024\log_2Q))\). Suppose the normalized period of every characteristic in a finite family is purely dyadic or is \(d_p=2^aQ\) with \(2^a\le B(Q)\). Then neither admissible input parity is covered. This admits arbitrarily large binary powers with every fixed odd prime, and an arbitrary finite number of odd primes and characteristics simultaneously.

In particular, a full cover must contain a characteristic whose normalized period has two distinct odd prime divisors, or one whose normalized period \(2^a q^j\) satisfies \(2^a>\max(2,(q^j)^{1/3}/(1024\log_2(q^j)))\).

## Independent odd coordinates

In the finite family fix both even-index variables \(i,k\) at \(s=2i,t=2k\) modulo a sufficiently high power of two for all the periods, and fix both modulo 3. The remaining \(q\)-adic digits for distinct odd \(q\) are independent. For each \(q\), the permitted \(a=0,1\) families already have a uniform surviving fraction greater than \(1/100\) in every conditional grid by the doubled-prime-power and coupled-ternary results. These lower bounds require only the first binary bit and thus still hold with every remaining binary digit fixed.

For each admitted \(a\ge2\) and normalized \(2^aQ\), overcount the two possible true periods by \(D=2^{a+1}mQ,\ m=1,3\). Only \(m=3\) is necessary at \(q=3\). With the other coordinates fixed the Binet variables independently run through cosets of order \(Q\), including when \(q=3\) and one ternary digit is fixed. The maximum probability of a prescribed residue is bounded by \(\max(10Q^{-4/3},48/p)\). The exceptional characteristic 5 is in the already handled \(a=1\) family.

The product of all distinct exact-period-\(D\) primes divides \(F_D<2^D\). The two possible progressions are \(1,D/2-1\bmod D\), so \(p\ge Q\). Summing \(D/\log_2 Q\) over \(m\) and over all \(2^a\le B(Q)\) gives an upper count \(16B(Q)Q/\log_2Q\). Charge each prime \(10Q^{-4/3}\). Where \(a\ge2\) is present, \(B(Q)\) must equal its nonconstant term, so the sum across the \(Q\)-layer is at most \(160/(1024(\log_2Q)^2)\). Further, \(Q^{1/3}\ge4096\log_2Q>4096\); consequently \(x=\log_2Q>36\). For any fixed \(q\), these \(x\) are spaced by \(\log_2q>3/2\); the decreasing integral estimate bounds the sum of \(x^{-2}\) by \(1/36^2+2/(3\cdot36)\). The total geometric charge is below 0.003015.

Only those primes below \(6Q^{4/3}\) need a second \(48/p\) charge. The \(i\)-th member of an exact-period family is at least \(iD/4\). Thus their sum in that family is at most \(96(3+(4/3)\log Q)/(2^a mQ)\). Sum over \(m=1,3\) and every \(a\ge2\), obtaining \(64(3+(4/3)\log Q)/Q\le64/\sqrt Q\) for \(Q\ge2^{36}\). Its \(q\)-tower sum is at most \(192/2^{18}<0.000733\). Each fixed \(q\) loses less than 0.004 in total and retains more than \(1/200\) on every conditional grid. Multiply the finitely many conditional lower bounds, then apply the positive dyadic average. No stationarity of the surviving binary fraction across individual phase cells is required.

## An explicit pointwise modulus

Take \(H\le n/2,\ L=\log_\phi H\to\infty,\ K=\lfloor c\log L\rfloor\) for a fixed \(0<c<1\). For every odd prime power \(Q=q^j\le K\), take \(b(Q)\) to be the largest dyadic power at most \(B(Q)\). Let \(b_0\) be the largest power of two at most \(K\), and set \(G_T=\gcd(F_T,F_{T+1}-1)\). For positive \(x,y\) write \(E(x,y)=x/\gcd(x,y^x)\); this removes the full powers of all prime divisors of \(y\) from \(x\). Put \(X_Q=G_{6b(Q)Q}\). Define \(V_Q=X_Q\) when \(j=1\), and \(V_Q=E(X_Q,G_{6b(Q)Q/q})\) when \(j\ge2\). Use the following explicit lcm:
\[
 \mathcal H(K)=\operatorname{lcm}\big(G_{6b_0},\ V_Q:\text{odd prime power }Q\le K\big).
\]
Then \(\log\mathcal H(K)\asymp K^{7/3}/(\log K)^2\). Each sufficiently large \(n\) has \(L^{2-o(1)}\) distinct admissible positive odd residuals \(n-F_s-F_t^2=n-o(H)\), all coprime to \(\mathcal H(K)\). Every allowed type with odd part up to \(K\) is excluded, even if its normalized period itself exceeds \(K\).

A prime divisor of \(X_Q\) has \(d_p\mid b(Q)Q\). When \(j\ge2\), removing all primes of \(G_{6b(Q)Q/q}\) keeps exactly those with the full odd part \(Q\). For \(j=1\), the only other divisors have purely dyadic normalized period, which is already permitted. Conversely, every characteristic with permitted \(2^aQ\) and \(Q\le K\) divides the corresponding \(V_Q\). This use of each exponent separately ensures that a smaller \(q\)-power never inherits the wider binary allowance of a larger one. The common period is at most \(6b_0\operatorname{lcm}(1,\ldots,K)=L^{c+o(1)}\). Multiplying the fixed-cell \(1/200\) estimates gives survival at least \(\exp(-O(K/\log K))\) times a positive absolute dyadic constant. The complete period blocks in the separate index intervals \(s\in[L/3,L/2]\), \(t\in[L/20,L/10]\) give distinct shifts as in PRIME-POWER-POINTWISE.md. The density loss can be sharpened to \(\exp(-O(K/\log^3 K))\): for large \(q\), the geometric sum of the extra layers from \(j=1\) is \(O(1/\log^2 q)\); their characteristic-dependent costs are \(O((\log q)/q)\). The earlier four low-binary families cost \(O(q^{-1/3}/\log q)\). Partial summation over primes gives the improved estimate. At the earlier subexponential \(H\), the private coprime large-divisor and multiplicative-independence conclusions also hold.

For the size bound, every \(b(Q)Q\) is \(O(K^{4/3}/\log K)\); there are \(O(K/\log K)\) prime powers \(Q\le K\), since at most \(O(\sqrt K\log K)\) have exponent at least two. This proves the upper estimate. For \(K/2<q\le K\), put \(b_q=b(q)\). Here \(b_q\asymp K^{1/3}/\log K\), and \(V_q=G_{6b_q q}\) is retained in full. For \(4\mid D\), \(G_D=F_{D/2}\): for even \(u=D/2\) the Fibonacci matrix \(A\) satisfies \(A^u-A^{-u}=F_u(2A-I)\) by Binet or Cayley–Hamilton. The entries of \(2A-I\) have gcd 1, and multiplication by the unimodular \(A^u\) preserves this gcd. Also \(\gcd(G_D,G_E)=G_{\gcd(D,E)}\), since simultaneous returns of the matrix modulo any integer are equivalent to return after \(\gcd(D,E)\) by Bézout. The pairwise gcds of \(G_{6b_q q}\) for these large distinct \(q\) thus divide the common \(G_{6b_{\max}}\). Removing each term's gcd with this common integer gives pairwise coprime quotients: at any prime at most one original valuation exceeds the common base valuation. The logarithmic loss per term is \(O(b_{\max})\), negligible against \(\log G_{6b_q q}\gg b_q q\). The prime number theorem on this dyadic interval yields the lower estimate.

## A stronger envelope with an iterated logarithm

One may replace the displayed envelope by
\[
 B_*(Q)=\max\!\left(2,\frac{Q^{1/3}}{1024(1+\log_2\log_2Q)^2}\right).
\]
This is at least \(B(Q)\) whenever its previously nonconstant allowance can admit \(2^a\ge4\): that requires \(x=\log_2Q>48\), and \((1+\log_2x)^2<x\) on \(x\ge48\) by monotonicity of the ratio. The latter prerequisite follows directly for \(x\le48\) from monotonicity of \(2^{x/3}/x\) for \(x\ge5\) and \(2^{48/3}/48<4096\); for \(x<5\) the ratio is also below 4096.

Under \(B_*\), wherever \(a\ge2\) is newly admitted, still \(x>36\). The extra geometric charge for fixed \(q\) now sums to at most \(160/1024\) times the sum of \(f(x)=1/[x(1+\log_2x)^2]\) on an arithmetic progression of spacing \(h=\log_2q\). The decreasing integral bound gives
\[
 \sum f(x)\le\frac1{36\cdot6^2}+\frac{\log 2}{6h}.
\]
The characteristic-dependent loss is still at most \(192/2^{18}\). With \(h>2\) for \(q\ge5\), \(\log2<0.7\), the total additional loss is below 0.00997; the smallest available lower bound is the \(q=5\) value greater than 0.010688. At \(q=3\), use \(h>3/2\); the additional loss is below 0.01301, smaller than the established ternary 0.0157428. Every tower therefore retains more than \(1/2000\) on all conditional grids. The previous CRT and pointwise conclusions follow, allowing the sharper binary range.

Using \(B_*\) in the pointwise lcm, the same argument gives the larger
\[
 \log\mathcal H_*(K)\asymp
 \frac{K^{7/3}}{(\log K)(\log\log K)^2}.
\]
The extra large-\(q\) conditional loss is \(O(1/[(\log q)(\log\log q)])\) by the same integral starting at \(x=\log_2q\), which gives a pointwise survival factor at least \(\exp(-O(K/[(\log K)^2\log\log K]))\). Increasing \(K\) through sufficiently large values guarantees monotonicity of \(B_*(Q)\) past the constant part.

More generally, the proof accepts an arbitrary set of binary exponents for each \(Q=q^j\). If the extras start above a fixed large \(Q_0\), the all-layer geometric cost for that \(q\) is at most \(160\sum_j b(q^j)/[(q^j)^{1/3}\log_2(q^j)]\), where \(b(Q)\) is the largest permitted extra binary power and is zero when none is admitted. The characteristic-dependent cost beyond \(Q_0\) is \(O(Q_0^{-1/2})\). If their sum is below the applicable fixed-cell survival for each \(q\), CRT gives the same exclusion.
