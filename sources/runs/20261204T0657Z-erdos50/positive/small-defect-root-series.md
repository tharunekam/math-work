# Small defects in the rational root series

Fix a nonattained \(x=a/b\in(0,1)\) in lowest terms. For squarefree \(n\) put \(L_n=b\varphi(n)\), \(k_n=L_n-an\), \(g_n=\gcd(n,\varphi(n))\). For positive defect let \(A_n=L_n/k_n\) and \(W_n=1/(k_n\log^2(2A_n))\). The [rational series criterion](../negative/prime-cutoff-differentiation.md) says that a finite positive derivative requires \(\sum_{P^+(n)<A_n}W_n=\infty\), summing only positive defects.

## Exact dependence of the common divisor and fixed defect

If \(q>P^+(n)\) is prime and \(k_{nq}=k>0\), the parent defect \(j=k_n\) is positive and
\[
 jq=L_n+k,\qquad j(q-1)=an+k.
\]
Conversely this determines the only possible \(q\) for fixed \(n,k\), with primality and the size restriction still required. Direct cancellation gives
\[
 g_{nq}=g_n\gcd(n/g_n,q-1),\qquad
 \gcd(n,q-1)\mid k.
\]
The last divisibility follows immediately from the second predecessor identity. In particular, for \(k=1\), the test that no uncancelled parent prime divides \(q-1\) is automatic once the candidate is integral. Imposing it as an additional prime sieve would count the same constraint twice. Also \(\gcd(j,L_n)=\gcd(an,b\varphi(n))\) divides \(ab g_n\): cancel \(g_n\) and use the coprimality of the remaining two entries. An immediate return to the same defect \(k=j\) therefore requires \(j/g_n\mid ab\); it then has \(q=A_n+1\) and \(A_{nq}=A_n^2\). For the weights using \(\log(2A)\), their ratio tends to \(1/4\) as \(A_n\to\infty\); it is exactly \(1/4\) for the equivalent normalization with \(\log A\).

For distinct largest additions \(p,q\) and endpoint defects \(j=k_n>0,\ k=k_{npq}>0\), their intermediate defect \(s=k_{np}=jp-L_n>0\) divides
\[
 (jp-L_n)(jq-L_n)=L_n^2-jL_n+jk .
\]
It follows that every odd prime \(\ell\mid s\), \(\ell\nmid j\), has \(j(j-4k)\) a square modulo \(\ell\), allowing zero: modulo \(\ell\), the square \((2L_n-j)^2\) equals that discriminant. In particular, for a return \(j=k\), all primes of \(s\) outside \(6j\) are \(1\bmod 3\). Indeed \((L_n/j)^2-(L_n/j)+1=0\) in the residue field gives an element of order six. For fixed \(j,k\) the first equation and divisors of this explicit integer count all two-step returns from each specified parent. This condition by itself does not control the number or frequency of such parents.

## Summability of connected runs of small defects

Use the tree of increasing prime additions. Adjacent nodes are consecutive prefixes, with no omitted prime factor *between those prefixes*. Fix a finite set \(S\) of positive defects. For an entry node \(n\) of a connected run in \(S\), consider descendants reached without leaving \(S\). We may include nodes regardless of \(P^+(n)<A_n\) to get an upper bound.

If \(|S|\le3\), or if \(S\subset\{1,\ldots,8\}\), then the total weight of this entire subtree is \(O_{a,b,S}(W_n)\), uniformly in the entry. Each permitted child defect determines at most one prime. In the second case, all candidates lie in an interval of length at most \(7/j\le7\). Such an interval contains at most three primes exceeding 3: four odd integers in this span would have to be consecutive odd numbers, one of which is divisible by 3. For large \(A_n\) all candidate primes exceed 3. For parent and child defects \(j,k\in S\),
\[
 q=A_n+k/j,\qquad A_{nq}=A_n(q-1)j/k\asymp_S A_n^2 .
\]
Choose a constant \(\sqrt3<c<2\). Above a threshold depending only on \(S\), every edge satisfies \(\log(2A_{nq})\ge c\log(2A_n)\). The total weight in generation \(l\) is therefore \(\ll_S (3/c^2)^l W_n\), retaining only a single endpoint factor \(j/k\le\max S\). Its geometric sum gives the claim. Below the threshold, \(n=(jA_n-j)/a\) is bounded, so there are only finitely many additional small nodes and edges entering the large range.

An alternative covers any prescribed bound \(K\), when \(\operatorname{lcm}(1,\ldots,K)\mid L_n\) at entry. This divisibility persists because \(L_{nq}=L_n(q-1)\). Along a run in \(1\le k_m\le K\), the parent defect divides its child defect by \(k_{mq}=q k_m-L_m\). Hence there are at most \(\lfloor\log_2 K\rfloor\) strict rises along each path, and one possible child preserving each fixed defect. In generation \(l\) the number of nodes is bounded by \(C_K(l+1)^{\lfloor\log_2 K\rfloor}\), by choosing the positions and sizes of the increases. The same logarithmic growth inequality now gives a polynomial times a geometric decay. The total weight is again \(O_{a,b,K}(W_n)\). This needs the stated saturation at entry; no assertion that general nodes achieve it is used.

These are global summable classes if the entry rank (number of prime factors) is bounded beforehand. At each fixed rank bound \(J\), the closure of ratios of squarefree products with at most \(J\) primes consists only of ratios of products with at most \(J\) primes: from an arbitrary sequence, pass to a subsequence on which each ordered prime is fixed or tends to infinity. Nonattainment gives a positive gap from \(x\) on this compact set. For nodes in \(S\) the identity \(n=k_n/[b(\varphi(n)/n-x)]\) now bounds all such entries, so only finitely many occur. More generally, without a rank bound, the full contribution in the indicated defect set is finite whenever the qualifying component-entry weights are summable. Arbitrarily long bounded-defect chains therefore require no separate charge after those entries have been controlled.

**Unresolved entries.** For \(k=1\), unrestricted positive-defect parents can still enter by the prime test \(q=1+(an+1)/k_n\). Its gcd constraint is automatic, and the quadratic restriction controls only a prescribed extra predecessor. No bound has been proved here on the sum of first-entry weights over those parents, or on all nodes with other defects. Thus this reduction does not prove convergence of the full series.

## Unconditional summability of the strongly cancelled denominators

Write \(n=gD\), \(\varphi(n)=gu\), \(g=g_n\), and \(e=k_n/g=bu-aD>0\). Then \(A=bu/e=1+aD/e\), \(xD<u\le D\), and \(W_n=[g e\log^2(2A)]^{-1}\). At each specified reduced pair \((u,D)\) there is at most one squarefree pattern by [Erdős, Luca and Pomerance, Lemma 1](https://math.dartmouth.edu/~carlp/PDF/gcdnphin14.pdf). We count the nonnegative terms directly and do not assume an upper density or a derivative at \(x\).

For any \(\varepsilon>0\), the entire contribution of nodes satisfying
\[
 g\ \ge\ \frac{D}{\log D}(\log\log D)^{3+\varepsilon}
 \tag{1}
\]
is finite. With the further restriction \(e\le(\log D)^C\) for fixed \(C>0\), the weaker threshold
\[
 g\ \ge\ \frac{D}{(\log D)^2}(\log\log D)^{2+\varepsilon}
 \tag{2}
\]
suffices. Each threshold is required only at large \(D\). Bounded \(D\) gives finitely many ratios and patterns. In particular the respective simpler thresholds \(D/(\log D)^{1-\varepsilon}\), \(D/(\log D)^{2-\varepsilon}\) suffice.

**A shared divisor for the eligible numerators.** In a dyadic band \(Y\le A<2Y\), put \(t=\log(2Y)\). The approximation \(0<\varphi(n)/n-x\le1/Y\) and the [rational prime-count bound](../negative/prime-count-barrier.md) imply that, for \(s=\omega(n)\),
\[
 t\ll_b 2^s\log(2bs).
\]
Hence \(2^s\gg_b t/\log\log(10+t)\). Indeed if \(s>2\log(2+t)\) the conclusion is immediate, and otherwise bound the logarithm in the displayed inequality. Since \(n\) and \(g\) are squarefree, all but at most one of the \(s\) primes are odd and division by \(g\) can remove at most one factor of two. Thus \(2^{\max(0,s-2)}\mid u\). The integer numerators in this whole band share one power of two \(\gg_b t/\log\log(10+t)\), obtained by rounding the common logarithmic lower bound down to an integer power.

**An elementary smooth-number bound.** In a box \(X\le D<2X\), let \(L=\log X\), and let \(y\ge2\). Uniformly,
\[
 \#\{X\le D<2X:P^+(D)\le y\}
 \ll X\exp[-c L/\log(2y)] . \tag{3}
\]
For a uniformly chosen integer \(d\le\lfloor2X\rfloor\), put \(V=\sum_{p\le y}v_p(d)\log p\), \(\sigma=1/(2\log(2y))\). Expand \(e^{\sigma V}\) into a divisor sum with nonnegative coefficients by telescoping the powers at each prime. The elementary bound \(\Pr(l\mid d)\le1/l\) gives
\[
 \mathbb E e^{\sigma V}
 \le\prod_{p\le y}\left(1+\frac{p^\sigma-1}{p(1-p^{\sigma-1})}\right)
 \ll 1.
\]
Here \(p^\sigma-1\ll\sigma\log p\), \(1-p^{\sigma-1}\gg1\), and \(\sum_{p\le y}\log p/p\ll\log(2y)\). Smooth \(d\ge X\) has \(V\ge L\), so Markov's inequality gives (3).

**Summing by \(D\) and by \(u\).** Let \(R(X)\) be an upper bound for \(D/g\) among nodes retained in this denominator box. In each dyadic band \(Y=2^j\le A<2Y\), \(j\ge1\), write \(t=\log(2Y)\); note \(t\ll_a L\). Roots with \(A<2\) contribute only the pattern \(n=1\). Fixed \(D\) and \(e\) determine \(u\) and therefore at most one pattern. For a given \(D\), the candidate \(e\)'s satisfy \(aD/(2Y-1)<e\le aD/(Y-1)\), with total harmonic weight \(O(1)\), also when an endpoint is near one. Roots have \(P^+(D)\le P^+(n)<2Y\). Consequently (3) bounds the contribution of the joint box by
\[
 O\left(\frac{R(X)}{t^2}\exp[-c'L/t]\right). \tag{4}
\]

Alternatively fix \(u\), which lies between \(xX\) and \(2X\). For each \(e\) the equation \(aD=bu-e\) determines at most one integer denominator. The eligible \(e\)'s lie in \((bu/(2Y),bu/Y]\), again with total harmonic weight \(O(1)\). By the common power of two the number of possible \(u\)'s is \(O_b(X\log\log(10+t)/t)\), absorbing the harmless endpoint rounding since \(t\ll L\). This second bound for the same box is
\[
 O_b\left(R(X)\frac{\log\log(10+t)}{t^3}\right). \tag{5}
\]

Use (4) for \(t\le L/(C_0\log L)\), with \(C_0\) fixed large enough that its exponential factor is at most \(L^{-4}\). The sum of \(t^{-2}\) over dyadic band indices is bounded. For larger \(t\) sum (5), using \(t\asymp j+1\). The entire denominator box contributes at most
\[
 O_{a,b}\left(R(X)\frac{(\log L)^2\log\log(10+L)}{L^2}\right).
\]
Condition (1) makes \(R(X)\ll L/(\log L)^{3+\varepsilon}\). Summing over \(X=2^i\) now converges.

For (2), with \(e\le(\log D)^C\), one has \(\log(2A)\asymp_{a,C} L\). Use the common power-of-two divisor for all such numerators from the bound at \(t\asymp L\); it is \(\gg_{a,b,C} L/\log\log(10+L)\). Fixing \(u\) and summing all \(e\le (\log(2X))^C\) costs \(O_C(\log L)\). The box therefore contributes
\[
 O_{a,b,C}\left(R(X)\frac{(\log L)\log\log(10+L)}{L^3}\right).
\]
Use \(R(X)\ll L^2/(\log L)^{2+\varepsilon}\) and sum the boxes. This proves (2).

These estimates remove a range with strong cancellation even when the reduced denominator is large and the defects vary. They do not cover all bounded *absolute* defects: the identity \(g\mid k_n\) forces \(g\le k_n\), so a fixed absolute defect with growing \(D\) lies outside both ranges.

**Absolute-defect parity outside a finite set.** For every root outside a finite set one has \(v_2(k_n)=v_2(a)+\mathbf1_{2\mid n}\). Indeed \(v_2(L_n)\ge v_2(b)+\omega(n)-1\), whereas \(v_2(an)\le v_2(a)+1\). Violating the equality therefore bounds \(\omega(n)\) in terms of \(a,b\) only. The compactness argument above separates all these ratios from \(x\), uniformly bounding \(A_n\); root eligibility then bounds every prime factor, hence all such \(n\). When \(x>1/2\), a root cannot have even \(n\), as its ratio would be at most \(1/2\). In that case the only surviving absolute-defect valuation is \(v_2(a)\).

The two-bound proof of (1)–(2), including the smooth-number estimate and endpoint counting, was independently checked. The [companion denominator-multiplicity proof](../negative/high-cancellation-dyadic.md) uses additional theorems of Erdős, Luca and Pomerance to lower the all-defect threshold to \(D(\log_3 D)^{2+\varepsilon}/\log D\). Low cancellation with fixed absolute defect, especially arbitrary entries into defect one, remains outside these reductions.
