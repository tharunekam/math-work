# Pinning infinitely many prime-adic coordinates

Keep the notation of [RestrictedTranslations.md](RestrictedTranslations.md). Let \(S\) be a set of primes with counting function \(A(x)=\#\{p\in S:p\le x\}\). Suppose
\[
 A(x)=o\!\left(\sqrt{x/\log x}\right).
\]
For each \(p\in S\) prescribe one point \(v_p\in\mathbb Z_p\), with every digit fixed. At the other primes prescribe any of the sections in the linked note, with \(r_p=o(\log p)\) as \(p\) outside \(S\) tends to infinity. The two local extremum estimates and the simultaneous Baire conclusion still hold in the product with the coordinates in \(S\) pinned at \(v_p\). In particular one may fix infinitely many entire coordinates in advance. For example, any increasing prime sequence with \(p_j\ge j^3\) satisfies the counting hypothesis.

## Proof

Write \(h=\log N\). In the construction of the linked note put \(r_p=0\) on \(S\) when choosing \(g,y\). At primes in \(S\) up to \(y\) choose the prescribed coordinate in the prime-power CRT. Put \(P=h^2/\log h\). For \(p\in S\) with \(y<p\le P\), add a single congruence modulo \(p\), matching \(v_p\) against the shifted center. The extra logarithm of the shift period is bounded by
\[
 A(P)\log P=o(\sqrt{P\log P})=o(h).
\]
Thus the entire signed shift still costs \(o(1)\) in normalized harmonic weight. The step of the averaging progression is coprime to every prime outside \(S\) larger than \(y\).

Set \(w_p=v_p\) for every \(p\in S\). For a prime of \(S\) between \(y\) and \(P\), agreement of the first digit means only the multiples of its square can be affected. These are already included in the ordinary square tail. At primes of \(S\) above \(P\), charge every multiple at cost at most \(H_N/p\). The combined new charge is at most
\[
 H_N\sum_{p\in S,\ p>P}1/p=o(1).
\]
Indeed, for any \(\varepsilon>0\) and all large \(P\), the sum of reciprocals in the interval \((2^k P,2^{k+1}P]\) is bounded by \(\sqrt2\,\varepsilon\,2^{-k/2}/\sqrt{P\log P}\), using the counting hypothesis at its upper endpoint. Summing gives \(o(1/\sqrt{P\log P})\), and \(P\log P\sim2h^2\). All charges outside \(S\) obey the estimates of the linked note. The same maximizer, minimizer and Baire arguments finish the proof.

## What the cutoff measures

For a fully pinned prime, imposing its first digit by CRT costs \((\log p)/h\) in the signed-shift estimate. Discarding its multiples costs at most \(H_N/p\). The additive estimate that uses the cheaper of these two bounds has the following precise counting threshold. Define
\[
 W(h)=\sum_{p\in S,\ p\le e^h}\min\{(\log p)/h,\ h/p\}.
\]
Then \(W(h)\to0\) if and only if \(A(x)=o(\sqrt{x/\log x})\). For sufficiency split at \(P=h^2/\log h\) and use the two estimates above. For necessity take \(h=\sqrt{x\log x}\). Each prime in \((x/2,x]\) contributes at least \(c\sqrt{(\log x)/x}\) for all large \(x\) and some absolute \(c>0\). Hence \(A(x)-A(x/2)=o(\sqrt{x/\log x})\). To sum the dyadic bands, separate the part below \(\sqrt{x}\), which contributes at most \(\pi(\sqrt{x})=O(\sqrt{x}/\log x)\). For the remaining bands the logarithms are comparable to \(\log x\), and the resulting geometric series gives the claimed little-o bound. This equivalence describes the additive cost estimate. A necessity theorem for the underlying extremal-translation property remains open.

## An adjustable criterion for allowed digit sets

More generally, take arbitrary nonempty allowed sets with forbidden counts \(r_p\), including a singleton at a fully pinned prime, and arbitrary lifts. Put \(H=\log N\). It suffices that there exist \(y=y_N\to\infty\) and positive integers \(J=J_N\) such that
\[
 \pi(y)\log(H^3)=o(H),\qquad
 H\pi(y)/H^3+H\sum_{p>y}p^{-2}=o(1),\qquad
 \log(1+J)=o(H),
\]
and
\[
 \sum_{y<p\le N}
 \min\left\{\frac{\log p}{H},
  \frac H p\min\left(1,r_p\left(\frac1p+\frac1J\right)\right)\right\}=o(1).
\]
For \(p\le y\) match the selected lift modulo the largest power of \(p\) not exceeding \(H^3\), as before. The first bound implies \(y<H^3\) eventually, by the elementary prime counting bounds. For each \(y<p\le N\) choosing the first term in the minimum, append \(p\) to the CRT period and match some permitted first digit there. The total extra logarithm of the period is \(o(H)\). For every other prime the common step is invertible, so the proportion of the \(J\) shifts requiring a first-digit change is at most the displayed clipped probability. After averaging, the remaining first-digit error is \(o(1)\). High prime powers are covered by the second hypothesis. This proves the same extrema and Baire assertions. The finite sampling error \(r_p/J\) is needed when forbidden sets may grow rapidly.
