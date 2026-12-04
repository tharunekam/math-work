# Elimination of bounded small-prime products at the critical scale

Let \(x=a/b\in(0,1)\) in lowest terms be a nonattained rational. Suppose \(\mu([x-t,x+t])=O(t)\) as \(t\downarrow0\), as follows from finite differentiation. For each fixed \(K>0\), there is a fixed \(\eta_0>0\) such that for \(0<\eta\le\eta_0\), \(P\to\infty\), and \(h=\eta/P^2\), one has
\[
\Pr\left(|X-x|\le h,\ \prod_{p\le P}p^{B_p}\le K P\right)=o(h).
\]
This statement sums all possible patterns satisfying the displayed product bound. It uses the independently checked conditional estimate in [the nonresonant parent note](../positive/nonresonant-parent-bands.md).

For a given small-prime pattern \(d\mid\prod_{p\le P}p\), write \(r=\varphi(d)/d\), \(\Delta=r-x\). First eliminate *all* patterns with \(\Delta\ge D/P\), for any fixed \(D\ge8\), without restricting \(d\). Under the pattern, let \((Q,2Q]\) be the dyadic shell of the first selected prime above \(P\), \(Q=2^jP\). Delete the marked prime \(s\) in the shell. On a hit after insertion, the post-deletion product \(w\) is at most \(x+h+1/Q\), hence \(r-w\ge\Delta/2\) for large \(P\). All earlier free primes up to \(Q\) were absent. Thus the remaining tail \(U_Q=\sum_{p>Q} B_p/p\) satisfies \(U_Q\ge\Delta/2\), even after deletion. For fixed \(w\), the sum of insertion odds of eligible primes is \(O_x(1/Q+hQ)\) by integer spacing. Enforce the large-tail condition before dropping the preceding absence restrictions. The exponential Markov estimate of the parent note yields a conditional contribution
\[
\ll_x (Q^{-1}+hQ)\exp(-c\Delta Q\log\log Q)
\]
with an absolute \(c>0\). Summing in \(j\) gives \(O_{x,\eta}(P^{-1}e^{-c'\Delta P\log\log P})\). If there is no selected prime beyond \(P\), a hit here is impossible.

Group patterns with \(t/P\le\Delta<2t/P\), \(t=D\,2^j\). Their prior probability is \(O_{x,D}(t/P)\). Indeed the independent omitted loss is at most \(U_P\) of mean \(O(1/(P\log P))\). For each such pattern at least half its mass lies within \(3t/P\) of \(x\) for large \(P\). Use the finite upper density at \(x\) to bound the combined mass there, enlarging its constant to cover all radii by \(\mu(\mathbb R)=1\). The entire large-offset contribution is at most
\[
O_{x,\eta,D}\left(P^{-2}\sum_{j\ge0}(D2^j)e^{-c'(D2^j)\log\log P}\right)=o(h).
\]

For the remaining patterns with \(d\le KP\), nonattainment gives \(\lvert r-x\rvert\ge1/(bd)\). If \(r<x\), the gap exceeds \(h\) eventually and all additional factors decrease \(r\). Otherwise we are in the fixed band
\[
1/(bKP)\le \Delta<D/P,\qquad k=b\varphi(d)-ad\in\{1,\ldots,\lfloor bKD\rfloor\}.
\]
The effective target \(A=r/\Delta=b\varphi(d)/k\) has distance at least \(1/k\) from every eligible prime \(p>P\). Equality \(A=p\) would give \(\varphi(dp)/(dp)=x\), which contradicts nonattainment, since \(p\nmid d\). Thus the entire band under the product constraint is nonresonant with one common positive separation, for example \(1/(1+bKD)\). The conditional estimate in the companion note is \(O(\log\log P/(P\log P))\) uniformly after choosing \(\eta_0=\eta_0(x,b,K,D)>0\) sufficiently small. The prior band mass is \(O(1/P)\) by the preceding upper-density argument. Their product is \(o(h)\).

No control of all patterns \(d>KP\) is asserted. The admissible \(\eta_0\) may decrease with \(K\), so this result alone does not prove that \(d/P\to\infty\) conditioned on a single, \(K\)-independent critical window of width \(P^{-2}\).

**Stronger form with cancellation.** The same elimination holds with \(d\le KP\) replaced throughout the conclusion by \(D\le KP\), where \(D=d/\gcd(d,\varphi(d))\) is the denominator of the reduced ratio \(r=u/D\). The large-offset argument never used \(d\). In the remaining band use the nonzero integer \(k=bu-aD\) in place of \(b\varphi(d)-ad\). Then \(|r-x|\ge1/(bD)\); above \(x\), \(A=bu/k\) has denominator at most \(bKD_0\) when \(\Delta<D_0/P\), where \(D_0\ge8\) is the fixed displacement constant. The same separated-prime estimate applies, independently of the unreduced denominator. A fresh \(p>P\) exceeds every prime dividing \(uD\): indeed \(u\) divides \(\varphi(d)=\prod_{s\mid d,\ s\text{ prime}}(s-1)\), and \(D\) divides \(d\). The updated reduced denominator is exactly
\[
D'=\frac{Dp}{\gcd(D,p-1)}.
\]
Thus the surviving families must build a large product of selected primes *after* all such cancellations. The probability weights of their original cylinders remain the exact weights involving \(\varphi(d)\).

**Known arithmetic of the surviving denominators.** Erdős, Luca and Pomerance, *On the proportion of numbers coprime to a given integer*, Lemma 1, Algorithm A, and Theorems 4 and 6, prove that \(D\) is squarefree, \(\gcd(D,\varphi(D))=1\), and its largest prime equals the largest prime of \(d\). The reduced pair \((u,D)\) determines \(d\) uniquely, and \(\omega(d)\le v_2(u)+2\). All primes of \(d\) lie in the finite set \(S(D)\) of prime divisors of \(D\) and their recursively iterated prime divisors of \(p-1\). Their proof of Theorem 4 gives \(\#S(D)\le 1+\log D/\log 2\), and the total number of possible numerators per denominator is \(D^{o(1)}\). Thus, at a common cutoff, the prior odds of all patterns with a given denominator obey
\[
\sum_{d:\,\mathrm{den}(\varphi(d)/d)=D}\frac1{\varphi(d)}
\le \frac1{\varphi(D)}\prod_{p\in S(D),\ p\nmid D}\frac p{p-1}
\ll \frac{\log\log(3D)}{\varphi(D)}.
\]
The inequality uses \(D\mid d\) and sums over every subset of the remaining prime factors. The product of \(j\) such factors is maximal on the first \(j\) primes, so Mertens' bound gives \(O(\log(2j))\). These estimates count all numerators and give no factor proportional to the width of an interval about a prescribed \(x\). [Primary source](https://math.dartmouth.edu/~carlp/PDF/gcdnphin14.pdf).
