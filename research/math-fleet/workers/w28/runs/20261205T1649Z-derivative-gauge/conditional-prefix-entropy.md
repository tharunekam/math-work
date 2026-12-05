# Conditional entropy of an Euler prefix at a putative positive derivative

Let \(X=\prod_p(1-1/p)^{B_p}\), with independent \(\Pr(B_p=1)=1/p\), and suppose its CDF has finite derivative \(L>0\) at an interior \(x\). Write \(H=1/h,\ \alpha=30/43\), choose \(\alpha<t<1\), and set \(P=H^t,\ D=\prod_{p\le P}p^{B_p},\ R=\varphi(D)/D\). For either signed fixed half-window \(E=\{0<\pm(R-x)\le h\}\), write \(Q_H=\operatorname{Law}(D\mid E)\). All logarithms and entropies are natural.

We use the conditional prime-process theorem at a positive derivative: \(\Pr(E)\sim L/H\) and, on fixed compact exponent intervals inside \((\alpha,t)\), the selected \(\log p/\log H\) tend to a Poisson process of intensity \(du/u\). The top endpoint \(t\) is admissible for a prefix through \(H^t\), by conditioning on absence of full-law marks above the cutoff. We also state separately the improvement using the conditional two-band smoothing theorem.

**Consequences.** The Shannon entropy satisfies, for every \(\alpha<a<t\),
\[
 \liminf_{H\to\infty}\frac{\mathcal H(Q_H)}{\log H}
 \ \ge\ (t-a)+a\log(t/a)-1+a/t. \tag{1}
\]
As \(a\downarrow\alpha,\ t\uparrow1\) the right side tends to \(0.2511646981\ldots\). One additional prime-smoothing step increases this limiting coefficient to \(0.2781603164\ldots\) by (4) below. These are lower bounds. For every fixed \(t\) as above and every Rényi order \(0\le q<1\),
\[
 \frac{\mathcal H_q(Q_H)}{\log H}\longrightarrow\infty . \tag{2}
\]
Every list of at most \(H^C\) configurations, for any fixed \(C\ge0\), misses a positive limiting fraction in the sense of a uniform positive lower limit. The same statements apply to the *distinct* finite-prefix Euler ratios. If two squarefree integers have equal Euler ratios, cancel their common primes. The largest remaining prime appears in exactly one denominator, and divides none of the other prime or predecessor factors, which is impossible. No rationality of \(x\) is assumed.

## Information in the smallest visible prime

Put \(V(P)=\prod_{p\le P}(1-1/p)\). On the event \(E\), the individual probability is \(Q_H(m)=V(P)/(\varphi(m)\Pr(E))\). Since \(\varphi(m)/m=x+O(h)\), Mertens' theorem gives, uniformly,
\[
 -\log Q_H(m)=\log m-\log H+\log\log H+O_{x,t,L}(1). \tag{3}
\]
Here and below \(H\to\infty\) with fixed \(t\). For a squarefree prefix \(m_0\) with primes at most \(H^t\) and Euler ratio within \(C H^{-u}\) of \(x\), where \(0<u\le1\), we have \(m_0\gg_{C,x,L} H^u/\log H\). Indeed, assert precisely its prime bits up through \(H^2\); the specified pattern has probability \(\gg1/(m_0\log H)\). The independent tail displaces the product by at most \(H^{-u}\) with probability \(1-O(1/H)\), by its \(O(H^{-2})\) expected logarithmic decrement. The whole event lies in a ball of radius \((C+1)H^{-u}\), of mass \(O_{C,x,L}(H^{-u})\) uniformly when \(u\) is bounded away from zero. This is the moving-cylinder bound at the scales used here.

If the visible marks in \([a,t]\) are \(u_1<\cdots<u_k\) with \(1\le k\le K\), delete all of them. The residual Euler ratio lies within \(O_K(H^{-u_1})\) of \(x\), since a product of \(k\) inverse Euler factors differs from 1 by \(O_K(H^{-u_1})\). Consequently
\(\log m/\log H\ge u_1+\sum_i u_i-o_K(1)\). The original hit without deletion always gives \(\log m/\log H\ge1-o(1)\). For the limiting process define \(W=0\) when empty and \(W=\sum_i u_i+\min_i u_i-1\) otherwise. It is positive in the latter case since \(2a>1\). Equation (3), the conditional process limit on configurations with \(k\le K\), and then \(K\to\infty\) give (1): the mean of the sum is \(t-a\), the minimum has defective density \(a\,du/u^2\), and the nonempty probability is \(1-a/t\).

For every \(\delta>0\) any list of at most \(H^C\) atoms captures at most \(H^{-\delta}\) probability from atoms of information \(>(C+\delta)\log H\). The preceding truncation gives a missed lower limit at least \(\Pr(W>C)\), by letting \(\delta\downarrow0\). This is positive for every fixed \(C\), since the Poisson count has unbounded support. With probability bounded away from zero, \(Q_H(D)\le H^{-C}\) for arbitrarily large fixed \(C\). Thus \(\sum_m Q_H(m)^q=\mathbb E_{Q_H}[Q_H(D)^{q-1}]\gg_C H^{(1-q)C}\), proving (2), including the support-size convention at \(q=0\).

## One further smoothing step

When the smallest visible exponent is \(u\), examine the lower interval \((\alpha u,a)\). On the sector with this smallest visible mark, the next-band theorem gives the ordinary lower Poisson law, in the following partitioned sense. Partition \([a,t]\) into fixed bins and restrict the minimum to a bin \(B=[b_0,b_1]\). Use a lower interval \(A=[\alpha b_1+\epsilon,a-\epsilon]\). Conditionally on the presence of a mark in \(B\), its lower process is ordinary and independent of the *whole* visible process. To see the extension to the other visible bins, expand mixed factorial moments with one distinguished point in \(B\). In the two-band inverse-prime kernel integrate this point and the smallest selected point in \(A\). Every remaining visible shift, including points below \(B\), is \(O(1/V)\) for the upper prime cutoff \(V\) of the distinguished lower point, since the lower interval ends strictly below \(a\). The same estimate uniform in that shift gives the product factorial moments, including subintervals of \(A\). Weighting by the number in \(B\), followed by division on its positive support, gives the assertion. It therefore also holds after imposing absence in the visible bins below \(B\). The usual void conditioning above \(t\) transfers the statement to the prefix. This is a two-band application; it uses no information about lower exponents on an unbridged sector.

If the lower interval has a marked point, the deleted pattern's exponent bound gains \(\sum v+\min v-u\) for its lower exponents \(v\). This is positive since every \(v>\alpha u\) and \(2\alpha>1\). It gains zero when the interval is empty. First truncate all counts, then take the mesh of the visible partition and the endpoint margins to zero. The elementary Poisson expectations give the additional lower bound
\[
 \int_a^t\frac{a}{u^2}
 \left[a-\alpha u+\alpha u\log\!\frac{a}{\alpha u}
             -u\left(1-\frac{\alpha u}{a}\right)\right]du .
\]
Indeed the lower sum has mean \(a-\alpha u\), the defective mean minimum is \(\alpha u\log(a/\alpha u)\), and the lower-empty probability is \(\alpha u/a\). Truncation may be removed by monotonic convergence of the nonnegative gains on each fixed sector. Adding to (1) and taking \(a\downarrow\alpha,\ t\uparrow1\) gives
\[
 \liminf_{t\uparrow1}\liminf_{H\to\infty}
       \frac{\mathcal H(Q_H)}{\log H}
 \ \ge\ 2\alpha(1-\alpha)-\alpha^2\log(1/\alpha)
      +\tfrac12\alpha^2\log^2(1/\alpha)
 =0.2781603164\ldots . \tag{4}
\]

## Large counts and the arithmetic obstruction

A fixed exponent band has a fixed Poisson mean. There is no increasing-mean central limit theorem for its count. Given count \(k\) in the limiting process the positions are independent with density \(1/(u\log(t/a))\). Their sum satisfies the ordinary large-\(k\) central limit theorem and its continuous fixed-bin local version. Finite-prefix conditional approximations for fixed \(k\) can be diagonalized along a sufficiently slowly increasing \(k(H)\), even with relative accuracy for finitely many specified bins at each stage. No rate for such a diagonal or local estimate at a prescribed growing \(k(H)\) follows from fixed-order factorial moments or qualitative differentiability.

The unconditional entropy of the full bit vector is \(\sim t\log H\) by Mertens/partial summation, but a rare window of probability \(\asymp1/H\) can have higher conditional entropy. The finite list of all squarefree configurations has size \(2^{\pi(H^t)}\), compatible with (2). The preceding argument yields a direct arithmetic falsification criterion: any polynomial-size list carrying \(1-o(1)\) of the signed window's sum of \(1/\varphi(m)\) along a sequence rules out a finite positive derivative there. Establishing such an upper estimate at \(3/4\), \(5/8\), or another nonattained centre remains open.
