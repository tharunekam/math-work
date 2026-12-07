# Location and height of the maximizers of the relative modulus

Write \(M_\varepsilon(t)=F(t)-F(t(1-\varepsilon))\), \(H=1/\varepsilon\), \(K_H=6\log H/\log\log H\), where \(F\) is the continuous distribution function of \(X=\prod_p(1-1/p)^{B_p}\), with independent \(\Pr(B_p=1)=1/p\). For all sufficiently small \(\varepsilon\), every global maximizer has the form
\[
 t=(1+u)/2,\qquad 0\le u\ll\varepsilon^{59/40}.
\]
Moreover
\[
 0\le \sup_t M_\varepsilon(t)-M_\varepsilon(1/2)
   \ll \varepsilon^{59/80}\sqrt{K_H},\qquad
 0\le \sup_t M_\varepsilon(t)-[1-F(1-\varepsilon)]
   \ll \sqrt{\varepsilon K_H}.
\]
All implied constants are absolute. The proof uses the attained-ratio comparison from the companion note for the right side at \(1/2\) and its absolute remainder at \(1/2\).

Toulmonde's Theorem 2 and its proof in §7.1 put every maximizer in \([(1-\theta_0)/2,(1+\theta_1)/2]\), where \(L(z)=\exp\sqrt{\log z\log\log z}\), \(\theta_0=\exp(-L(H)^{1/6})\) and \(\theta_1\ll\varepsilon(\log H)^2L(H)^{-1/5}=o(\varepsilon)\). Suppose first \(t=(1-v)/2<1/2\). Compared with the window at \(1/2\), the upper endpoint loses at least \(1-F(1-v)\gg 1/\log(1/v)\). Indeed the joint sector \(B_2=1\) in that lost interval has exactly this mass by independence and the fact that a near-one product forces \(B_2=0\). The elementary lower bound also follows by suppressing all primes up to \(4/v\) then applying Markov's inequality to the residual multiplicative loss.

The lower endpoint gains \(F(w)-F(w(1-v))\), with \(w=(1-\varepsilon)/2\). Toulmonde's (30) and (31), uniformly in \(w\), bound this by
\[
 O\bigl(K(\alpha)/\log(1/v)+L(1/v)^{-1/5}\bigr),
 \qquad w(1-v)<\alpha\le w/(1-v^{3/8}).
\]
For \(v\le\theta_0\), \(v^{3/8}=o(\varepsilon)\), uniformly as \(H\to\infty\). Hence \(1/2-\alpha\asymp\varepsilon\). If \(\alpha=\varphi(n)/n\) with squarefree \(n\), this difference is at least \(1/(2n)\), and \(K(\alpha)=1/\varphi(n)\ll\varepsilon\). Otherwise \(K(\alpha)=0\). Also \(L(1/v)^{-1/5}\log(1/v)=o(1)\) uniformly in this range. The gain is strictly smaller than the loss, which excludes every negative displacement.

Now let \(t=(1+u)/2\), \(0<u\le\theta_1\). The upper endpoint gains \(F((1+u)/2)-F(1/2)\ll\sqrt{uK_{1/u}}\) by the companion theorem, replacing its relative parameter by \(u/(1+u)\). The lower endpoint loses at least the contribution of \(B_2=1\), which equals the full near-one probability in
\[
 J=[1-\varepsilon,(1-\varepsilon)(1+u)]
\]
by exactly the same conditioning. Both endpoints of \(J\) lie below 1 for small \(\varepsilon\). Primes \(p\) with \(1-1/p\) in the middle third of \(J\) form a real interval of length \(\asymp uH^2\) inside \([H,2H]\). Suppose \(u\ge C H^{-59/40}\) for a sufficiently large absolute \(C\). Baker, Harman and Pintz, p. 562, give \(\pi(z+z^{21/40})-\pi(z)\gg z^{21/40}/\log z\). Fit disjoint intervals of these lengths, successively starting at the preceding right endpoint, into the prime interval. The possible last incomplete interval costs \(\le (2H)^{21/40}\), at most half its length for large \(C\). There are consequently \(\gg uH^2/\log H\) eligible primes.

For each such \(p\), require it to be the unique selected prime through \(H^2\). This has probability \(V(H^2)/(p-1)\), with \(V(z)=\prod_{q\le z}(1-1/q)\), and the events are disjoint. The mean relative loss from larger primes is at most \(\sum_{q>H^2}q^{-2}\ll H^{-2}\). Independently, the tail loss is below \(u/8\) with probability \(1-o(1)\), since \(u\gg H^{-59/40}\). This retains the product in \(J\). Mertens' theorem gives lost mass \(\gg uH/(\log H)^2\), which strictly exceeds the upper gain throughout this range: \(K_{1/u}\ll K_H\) and \(\sqrt u\,H\gg H^{21/80}\). Thus every nonnegative maximizing displacement satisfies \(u\ll H^{-59/40}\).

The maximal excess above \(M_\varepsilon(1/2)\) is bounded by the upper-endpoint gain at the largest permitted displacement, using monotonicity of \(F\). The companion theorem at \(1/2\) also bounds \(M_\varepsilon(1/2)-[1-F(1-\varepsilon)]\) between zero and \(O(\sqrt{\varepsilon K_H})\). These give the two height estimates. No assertion that \(1/2\) itself maximizes all sufficiently short windows follows.

Vincent Toulmonde, “Module de continuité de la fonction de répartition de \(\varphi(n)/n\),” *Acta Arithmetica* 121 (2006), 367–402, Theorem 2, Lemmas 2, 8 and 9, [primary text](https://www.impan.pl/shop/en/publication/transaction/download/product/83896). R. C. Baker, G. Harman, J. Pintz, “The difference between consecutive primes, II,” *Proceedings of the London Mathematical Society* (3) 83 (2001), 532–562, [primary text](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf).
