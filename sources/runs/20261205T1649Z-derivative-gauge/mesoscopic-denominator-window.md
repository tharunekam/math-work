# Large moving-prime denominators in actual signed Euler windows

Let \(X=\prod_p(1-1/p)^{B_p}\), with independent bits of mean \(1/p\). Fix a compact interval \(J\subset(0,1)\) and a bounded interval \(I\) of positive length. Both signs of \(I\) are allowed. Put \(h=H^{-1}\). In this note every lower bound concerns the full Euler product, including the primes beyond the construction.

For \(U\to\infty\) with \(\log U=o(\log H)\), reserve the band \(\mathcal B=[U,U^{1.01}]\). If \(k\) is a nonnegative integer and \(k/U=o(1)\), then for constants \(C,c,c_1>0\) depending only on \(I,J\), uniformly for \(x\in J\),
\[
 \Pr\!\left(X\in x+hI,\quad \sum_{p\in\mathcal B}B_p=k\right)
 \ \ge\ {c h\over(\log H)^C}\,{c_1^k\over k!}.                         \tag{1}
\]
In particular put \(j=(\log\log H)^{1/4},\ U=H^{1/j},\ k=\lceil j^2\rceil\). Then
\[
 \Pr\!\left(X\in x+hI,\quad
     \sum_{U\le p\le U^{1.01}} B_p{\log p\over\log H}\ \ge j\right)
                   \gg_{I,J}{h\over(\log H)^{C'}}.                    \tag{2}
\]
All the primes providing this diverging normalized denominator have exponents in \([1/j,1.01/j]\), tending to zero. On the configurations constructed for (2) their total additive displacement \(\sum B_p\log(p/(p-1))\) is \(O(k/U)=o(1)\). Stirling's elementary bound \(\log k!\le k\log k=o(\log\log H)\) absorbs the mark cost.

## Keeping the selected band exact

For each squarefree \(d\) made of \(k\) distinct primes of \(\mathcal B\), \(R_d=\varphi(d)/d=1+O(k/U)\). We require exactly this pattern on the band. Fix \(a\in\mathbb R,\delta>0\) with \([a-2\delta,a+2\delta]\) inside \(I\), and construct the complement towards \(t=(x+ah)/R_d\). These targets lie in one fixed compact subinterval of \((0,1)\), and \(R_d\le1\).

Choose a lower threshold \(Q_0\) sufficiently large for the estimates below. There is a finite bank of squarefree seeds, independent of the target in this compact interval, such that at least one seed has Euler ratio \(r>t\), with \(Q=r/(r-t)\in[Q_0,Q_1]\) for a fixed \(Q_1\), and largest seed prime strictly below \(Q\). For each individual \(t\), greedily accept primes in increasing order when the ratio remains strictly above \(t\). There are arbitrarily large rejections since accepting every subsequent prime would send the product to zero. At a rejected prime \(p>2Q_0\), \(r>t\), \(Q\ge p\), and all selected primes are strictly smaller. This same seed meets the strict inequalities \(Q>Q_0,\ Q>P^+(\text{seed})\) and a finite upper bound on \(Q\) throughout a neighbourhood of \(t\). Take a finite subcover. Its seeds have uniformly positive reciprocal totient and avoid the moving band once \(U\) is large.

Write \(g=r-t\). At a node with \(g>\delta h\), insertion of \(p=Q+u>Q\) gives
\[
 g'=gu/p,\qquad Q'=Q+Q(Q-1)/u.
\]
When \(gQ^{-1/4}>2\delta h\), use \(Q^{3/4}\le u\le Q^{7/8}\). Each child has \(g'>\delta h,\ Q'>2p\) and \(Q'>Q^{17/16}\). Maintain \(Q<U/2\) or \(Q>2U^{1.01}\) by deleting the children with \(U/2\le Q'\le2U^{1.01}\). A parent below \(U/2\) has \(p<2Q<U\), and a parent above \(2U^{1.01}\) uses only primes above the band.

The discarded children leave uniform branching weight. If the forbidden range meets the \(Q'\)-range when \(Q<U/2\), then \(Q\to\infty\), and \(U/2\le Q+Q^{5/4}\) implies \(\log U\le(5/4+o(1))\log Q\). Also \(Q'=Q^{9/8+o(1)}\) or larger for every permitted initial \(u\). Consequently the preimage of the forbidden range in \(\log u\) has length at most
\[
 \log(4U^{.01})+o(1)\le(.0125+o(1))\log Q.
\]
Indeed \(\log u=\log(Q(Q-1))-\log(Q'-Q)\), and replacing \(\log(Q'-Q)\) by \(\log Q'\) costs \(o(1)\) uniformly on the full initial range. The full length in \(\log u\) is \((1/8)\log Q\). Removing one interval leaves \(\gg\log Q\) complete dyads for \(u\). When the ranges do not meet all complete dyads remain.

Each retained dyad \(V\le u\le2V\) contains \(\gg V/\log Q\) primes of the form \(p=Q+u\), because \(V\gg Q^{3/4}\). Hence
\[
       \sum_{\text{retained }p}{g\over(p-1)g'}
        =\sum_{\text{retained }p}{p\over(p-1)(p-Q)}\ge c_2>0.          \tag{3}
\]
The required prime-number theorem is the classical short-interval theorem valid above exponent \(7/12\). A source is D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan identity*, Canad. J. Math. 34 (1982), 1365–1377, [DOI](https://doi.org/10.4153/CJM-1982-095-9).

If \(g>\delta h\) but \(gQ^{-1/4}\le2\delta h\), use all \(p\) for which \(g'\in[\delta h/4,\delta h/2]\) and stop. Since \(r\gg_J1\), this case requires \(Q\gg_{I,J}H^{4/5}\), well above the entire moving band. The interval in \(p=Q/(1-g'/g)\) lies between \(Q\) and \(2Q\) and has length \(\asymp Qh/g\gg Q^{3/4}\). Its sum of odds \(1/(p-1)\) is \(\gg h/(g\log H)\). A seed with \(g\le\delta h\) can stop immediately. All other paths have \(O(1+\log\log H)\) steps by the growth of \(Q\) while \(Q\ll_I H\). Backward induction with (3) gives terminal complement odds sum \(\gg h/(\log H)^{C_0}\), including the seed factor. Indeed each step transfers a bound proportional to \(1/g'\) into one proportional to \(c_2/g\). The seed gap is bounded above by 1.

Exactly each resulting full terminal prime pattern can be imposed through \(H^3\). Its ordinary probability equals \(V(H^3)/(\varphi(d)\varphi(n))\), where \(n\) is its complement and \(V(z)=\prod_{p\le z}(1-1/p)\gg1/\log z\). For the one seed chosen at each target, increasing prime order recovers every complement path uniquely. Different \(d\)'s are distinguished by the exact reserved-band pattern. The log-tail beyond \(H^3\) has mean \(O(H^{-3})\), independently, hence is at most \(\delta h\) with probability tending to one. Before this tail the ratio differs from \(x+ah\) by at most \(\delta h\), so every designated completion lies in the signed interval.

Finally \(\sum_{p\in\mathcal B}1/(p-1)\to\log(1.01)>0\). In the sum of ordered distinct \(k\)-tuples, each new choice loses at most \(k/(U-1)=o(1)\) in available odds. Thus the sum of \(1/\varphi(d)\) is at least \(c_1^k/k!\). The common Mertens factor and the complement bound prove (1).

## A fixed-factor variant and the conditional implication

For the band \([U,2U]\) the same exclusion rule preserves the complement tree, using forbidden next thresholds \([U/2,4U]\) instead. The loss in \(\log u\) is \(O(1)\) in place of \(.0125\log Q+o(\log Q)\). Here the available prime odds are \(\asymp1/\log U\). If \(k\log U/U=o(1)\), replace \(c_1^k/k!\) in (1) by \((c_3/\log U)^k/k!\). For \(U=\exp(\sqrt{\log H})\), \(k=\lceil\sqrt{\log H}\log\log H\rceil\), this gives signed fine mass at least
\[
 H^{-1}\exp\{-O_{I,J}(\sqrt{\log H}(\log\log H)^2)\}
\]
and normalized denominator in that single dyad at least \(\log\log H\).

At a point with finite positive derivative, \(\Pr(X\in x+hI)\asymp h\). Dividing (2) by this quantity gives a conditional lower bound \(\gg(\log H)^{-C'}\) for the large-denominator event at exponents tending to zero. Thus an \(O(H^{-\epsilon})\) upper bound for this conditional event is impossible for every fixed \(\epsilon>0\). The lower bound tends to zero and does not decide qualitative conditional tightness or the derivative itself.
