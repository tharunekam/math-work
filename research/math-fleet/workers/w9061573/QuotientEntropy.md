# The first-hit quotient must be spread across scales for rough moduli

Let \(E\) be a set of active first hits through \(X\), of normalized harmonic mass \(\alpha>0\). Choose one of these integers with probabilities proportional to \(1/n\). For its assigned modulus \(q\), normalize \(0\le a_q<q\) and write \(n=a_q+kq\). Activation gives \(k\ge1\). Assume each such modulus is \(y\)-rough, meaning its least prime divisor is greater than \(y\), and take \(2\le y\le X\). The bound also holds after first restricting the selected hits to survivors of another finite head.

For each \(q\) choose any list \(W_q\) of at most \(M\) dyadic quotient intervals \([2^j,2^{j+1})\), in any locations. The selected first hits satisfy
\[
\Pr_E(\lfloor\log_2 k\rfloor\in W_q)\ll \frac{M}{\alpha\log y}.
\]
Here a list of interval indices may equivalently be used for \(W_q\). For one fixed modulus and interval the unnormalized sum is at most
\(\sum_{k=2^j}^{2^{j+1}-1}1/(qk)\le1/q\).
Sum over the selected moduli once each and use
\[
\sum_{q\le X,\ P^-(q)>y}1/q
\le\prod_{y<p\le X}(1-1/p)^{-1}\ll \log(2X)/\log y
\]
by Mertens. Divide by \(\alpha H_{\lfloor X\rfloor}\). Overcounting non-first hits in the per-bin upper bound is harmless.

In particular taking the most likely bin separately for each \(q\) bounds the mean optimal one-bin prediction probability by \(C/(\alpha\log y)\). Conditional Shannon entropy is at least minus the logarithm of that probability: for each \(q\) the Shannon entropy is at least \(-\log\max_j\Pr(J=j\mid q)\), and Jensen then gives the claim after averaging. Thus a mechanism carrying fixed positive harmonic mass in moduli with drifting least prime factor must distribute that mass over an increasing number of quotient scales. This criterion allows arbitrary residues. Large numbers of large prime factors, as required by [CounterexampleReduction.md](CounterexampleReduction.md), do not guarantee a large least prime factor.
