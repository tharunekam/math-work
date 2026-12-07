# Three short gaps at cubic density one

Let \(P(t)\) count the ordered pairs of disjoint three-element subsets of an integer \(B_3\) set \(A\subseteq[1,N]\) with sum difference \(t\), and \(m=|A|\). Let \(c=\inf\|\phi*\phi\|_2^2\), over nonnegative probability densities on a real unit interval. White proved \(0.574636066\le c\le0.574642912\). [White, Theorem 1.1](https://doi.org/10.4153/S0008439523000565)

Suppose \(m^3/N\to\lambda>0\). For any fixed integer \(k\ge2\) and every sequence of positive integers \(h=o(N)\),
\[
 \liminf_{N\to\infty}\frac1N\sum_{j=1}^{k-1}(k-j)P(jh)
 \ \ge\ \frac{(\sqrt{kc\lambda/2}-1)_+^2}{9c}.
\]
For \(k=4\) the right side is positive as soon as \(\lambda>1/(2c)\), in particular at cubic density one. At \(\lambda=1\) the lower bound for \([3P(h)+2P(2h)+P(3h)]/N\) exceeds \(0.001\). Thus even at the conjectured optimum every such step has linearly many pairs collectively at its first three gaps. A single sparse triple of gaps would imply \(\lambda\le1/(2c)<0.871\). An assumption only about the limsup of \(m^3/N\) gives the displayed conclusion on a subsequence attaining it.

## Proof

Use the signed sites \(S=\{a+b-d:a,b,d\in A\ {\rm distinct},\ a<b\}\), \(s=|S|=m(m-1)(m-2)/2\). Write \(T(n)\) for the ordered count \(a+b-d=n\) allowing repetitions, and \(r_S(t)=|S\cap(S+t)|\). Signed uniqueness gives \(T=2\,1_S+E\) with \(E\ge0,\ \sum E=3m^2-2m\). For \(t\ne0\), \(r_S(t)\le9P(t)+18m^2\) by canceling shared labels, then giving each genuine disjoint pair its nine choices of signed descriptors. [Finite counting proof](ThreeShortTripleGaps.md)

Fix a smooth nonnegative unit-interval probability density \(\phi\) supported in \([0,1]\). Let \(a=\|\phi*\phi\|_2^2\), \(\phi_H(x)=H^{-1}\phi(x/H)\), \(B=\phi_H*\phi_H\), \(K=B*\widetilde B\), and \(W(x)=\sum_{d\in A}K(x-d)\), where \(\widetilde B(x)=B(-x)\). These operations use ordinary real convolution. The kernel is nonnegative and has integral one. Its supremum is \(a/H\) by Cauchy–Schwarz, with equality at zero. Its Lipschitz constant is \(O_\phi(H^{-2})\) by scaling the fixed smooth kernel. Uniform Riemann summation gives \(\sum_{n\in\mathbb Z}W(n)=m(1+O_\phi(1/H))\).

Put \(G(x)=\sum_{d\in A}\phi_H(x-d)\). Expanding the convolutions gives
\[
 \sum_{n\in\mathbb Z}T(n)W(n)=\|G*G\|_2^2
             \ge \frac{c\,m^4}{N-1+H},
\]
since \(G\) has mass \(m\) in an interval of length \(N-1+H\). Also \(\|W\|_\infty\le ma/H\). Thus
\[
 2\sum_{x\in S}W(x)\ge \frac{c m^4}{N-1+H}-(3m^2-2m)ma/H .
\]

Let \(C_h=\sum_{j=1}^{k-1}(k-j)r_S(jh)\). Each integer covered \(n\) times by the translates \(S,S+h,\ldots,S+(k-1)h\) satisfies \(n\le1+\binom n2\). Testing this with \(W\) and summing gives
\[
 k\sum_{x\in S}W(x)-O_{k,\phi}(s m h/H^2)
 \ \le\ m(1+O_\phi(1/H))+(ma/H)\,C_h .
\]
For \(H=xN\) with fixed \(x>0\), divide by \(m\). The error from repeated labels tends to zero since \(m^2/H\to0\), and the shift error does so since \(sh/H^2=O(h/N)\). Combining with \(C_h\le9\sum_{j=1}^{k-1}(k-j)P(jh)+O_k(m^2)\) yields the lower bound
\[
 \liminf \frac1N\sum_{j=1}^{k-1}(k-j)P(jh)
       \ge \frac{x}{9a}\left(\frac{kc\lambda}{2(1+x)}-1\right).
\]
The supremum of the numerator over \(x\ge0\) is \((\sqrt{kc\lambda/2}-1)_+^2\).

Finally take smooth nonnegative test densities with \(a\downarrow c\), after taking the sequence limit for each fixed density. For completeness, convolve a near-minimizing density with a smooth probability supported in an interval of width \(\delta\), then compress the new support back to unit length. Convolution cannot increase the squared autoconvolution norm before compression, by Young's inequality. Compression increases it by the length factor \(1+\delta\). This proves the required approximation and the assertion.

At fixed \(k\), each old label belongs to at most \(2(k-1)\binom{m-1}{2}\) different counted pairs over all the gaps. A positive lower bound above therefore gives a matching of order \(m\) on distinct six-label supports by greedy selection. These estimates apply to all integer \(B_3\) sets. They supply necessary conditions on triple-sum differences, with the unrestricted coefficient-one upper bound still open.
