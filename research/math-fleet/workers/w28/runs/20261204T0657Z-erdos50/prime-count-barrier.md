# A lower bound on the number of primes in any local pattern

Let \(x\in(0,1)\), \(r_q=\varphi(q)/q\), and suppose there are \(\tau>0,\ c>0\) such that every positive squarefree \(q\) satisfies \(\lvert r_q-x\rvert\ge c q^{-\tau}\). We may decrease \(c\) so that \(c\le 1\).

**Lemma.** Let \(m\) be squarefree with \(k=\omega(m)\ge1\) and \(|r_m-x|\le h\), where \(0<h<c/2\). Then

\[
\left(\frac c{2h}\right)^{1/\tau}
\ \le\ \left(\frac{2k}{c}\right)^{((1+\tau)^k-1)/\tau}.
\]

Write the prime factors in increasing order, \(p_1<\cdots<p_k\), and let \(Q_j=p_1\cdots p_j\), \(Q_0=1\). The final denominator obeys \(Q_k\ge(c/h)^{1/\tau}\). Until the first \(s\) with \(Q_s\ge(c/(2h))^{1/\tau}\), the intermediate \(r_{Q_j}\) is greater than \(x\). Indeed it lies above \(r_m\ge x-h\) and is more than \(2h\) from \(x\). Consequently
\[
c/(2Q_j^\tau)\ \le\ r_{Q_j}-r_m
\le 1-\prod_{i=j+1}^k(1-1/p_i)
\le (k-j)/p_{j+1}.
\]
Hence \(Q_{j+1}\le (2k/c)Q_j^{1+\tau}\) for all \(j<s\). Iterate the logarithmic recurrence starting from \(Q_0=1\) and use \(s\le k\) to obtain the assertion.

For any sequences \(h\downarrow0\) and squarefree \(m=m(h)\) satisfying this condition, it follows that
\[
\liminf_{h\to0} \frac{\omega(m)}{\log\log(1/h)}
\ \ge\ 1/\log(1+\tau).
\]
To justify the second logarithm in this deduction, restrict to any subsequence where this ratio stays bounded. There \(\log\log(2k/c)=o(\log\log(1/h))\). Any failure of the liminf inequality would give just such a bounded subsequence on which the ratio falls below the asserted bound by a fixed margin.

**Rational centres.** For nonattained \(x=a/b\) in lowest terms take \(c=1/b,\tau=1\), using \(|b\varphi(q)-aq|\ge1\). The exact bound is \(1/(2bh)\le(2bk)^{2^k-1}\).

**All hypothetical finite-derivative points.** If \(F\) has a finite derivative at a nonattained interior \(x\), the necessary condition in [Moving prime cylinders](moving-cylinder-obstruction.md) gives for each \(\tau>1\) the required lower bound with a constant \(c=c(x,\tau)>0\). Indeed \(|r_q-x|\ge 1/(q\log q)\ge q^{-\tau}\) eventually, and finitely many small values are absorbed into \(c\). Sending \(\tau\) down to 1 shows that *every* finite prime pattern lying within \(h\) of such an \(x\) has
\[
\omega(m)\ \ge\ (1/\log 2-o(1))\log\log (1/h).
\]
This consequence also follows from the earlier, weaker, positive-liminf obstruction; it needs no assumed modulus of differentiability or unpublished novelty claim.

**Consequence for a finite cutoff.** Fix \(K>0\), \(Y=h^{-K}\), and let \(m\) be the product of the primes up to \(Y\) selected by independent Bernoulli variables of means \(1/p\). Put \(a=1/\log 2\) and \(I(a)=a\log a-a+1>0\). For a finite-derivative \(x\) the preceding lemma and exponential Markov give
\[
\Pr(|r_m-x|\le h)\le(\log(1/h))^{-I(a)+o(1)}.
\]
Indeed for fixed \(s>1\), \(\mathbb E s^{\omega(m)}=\prod_{p\le Y}(1+(s-1)/p)\le\exp((s-1)(\log\log Y+O(1)))\), by Mertens' estimate. Optimize at \(s=a\). This calculation identifies a necessary large deviation among the selected primes. It does not preclude local mass comparable to \(h\): the displayed upper bound is much larger than \(h\). The constant and cutoff restrictions must be retained when comparing this result with a tangent or a global concentration estimate.
