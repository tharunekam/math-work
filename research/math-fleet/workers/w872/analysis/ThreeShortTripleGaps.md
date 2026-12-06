# Three short gaps between disjoint triple sums

For an integer \(B_3\) set \(A\subseteq[1,N]\) of size \(m\ge1\), let \(P(t)\) count ordered pairs of disjoint three-element subsets \((U,V)\) with \(\sum U-\sum V=t\). Write \(s=m(m-1)(m-2)/2\). For all positive integers \(h,H\),
\[
 9\sum_{j=1}^3(4-j)P(jh)
 \ \ge\ H\left(\frac{2m^3}{2N+H}-1\right)
       -114m^2+4m-\frac{6sh}{H}.                                      \tag{1}
\]
In particular, along a sequence with \(N\to\infty\), \(m^3/N\to\lambda>1\), every choice of positive \(h=o(N)\) satisfies
\[
 \liminf \frac{3P(h)+2P(2h)+P(3h)}{N}
   \ \ge\ \frac{2}{9}(\sqrt\lambda-1)^2.                              \tag{2}
\]
Thus a single such progression of three gaps on which the count is \(o(m^3)\) suffices for the coefficient-one upper bound. The gaps are actual integer differences. The six labels in each counted pair are distinct.

## A finite packing inequality

Let \(S=\{a+b-c:a,b,c\in A\text{ distinct},\ a<b\}\). Each descriptor gives a different integer. Indeed equality of two signed values gives equal three-term multisets after moving the negative terms across. As each negative differs from both its positive labels, the negatives agree, and then the unordered positive pairs agree. Hence \(|S|=s\). Let \(r_S(t)=|S\cap(S+t)|\) and \(C=\sum_{j=1}^3(4-j)r_S(jh)\).

Use counting measure on the integers, unnormalized convolution, and reflection \(\widetilde f(x)=f(-x)\). Put \(F=1_A\), \(B_H=1_{[0,H-1]}/H\), \(K=B_H*\widetilde B_H\) and \(W=F*K\). Then \(\sum W=m\), \(\|W\|_\infty\le m/H\) and \(|W(x+d)-W(x)|\le m|d|/H^2\). By expanding the convolution and applying Cauchy–Schwarz on an interval of at most \(2N+H\) sites,
\[
 \sum_x(F*F*\widetilde F)(x)W(x)
  =\sum_x|(F*F*B_H)(x)|^2\ \ge\frac{m^4}{2N+H}.
\]
The ordered signed-triple count equals \(2\,1_S\) plus a nonnegative remainder of total mass \(m^3-2s=3m^2-2m\). Thus
\[
 2\sum_{x\in S}W(x)\ge \frac{m^4}{2N+H}-(3m^2-2m)\frac mH .
\]

The translates \(S+jh\) for \(j=0,1,2,3\) have total pairwise intersection size \(C\). A point covered \(n\) times satisfies \(n\le1+\binom n2\). Testing the four translates against \(W\) gives
\[
 4\sum_{x\in S} W(x)-6s m h/H^2
 \le \sum_{j=0}^3\sum_{x\in S}W(x+jh)\le m+(m/H)C .
\]
Combining proves (1) with \(C\) on the left and \(-6m^2+4m\) in place of \(-114m^2+4m\).

## Removing shared labels

For \(t\ne0\) the ordered four-label count \(a+b-c-d=t\) is at most \(4m\). At fixed \(a\), proper representations \(c+d-b=a-t\) give at most two choices by signed uniqueness, which also allows a doubled positive. The remaining cases have \(a-t\in A\), with at most one such \(a\) by uniqueness of nonzero differences. For this \(a\) at most \(2m\) degenerate choices occur.

An ordered six-tuple with three positives and three negatives at difference \(t\) that repeats a label across the two sides has at most \(9m(4m)\) choices by canceling one repeated pair. A repetition within a side has at most \(6m^2\cdot 6\) choices, by specifying the pair of positions, the repeated label, the remaining label on that side, and the order of the determined opposite triple. The union has size at most \(72m^2\).

A comparison of two descriptors in \(S\) gives four ordered six-tuples by ordering the positive pair of each descriptor. The ordered tuple with designated slots recovers both descriptors. Thus at most \(18m^2\) comparisons repeat a label. Each oriented pair of disjoint three-subsets at difference \(t\) gives exactly nine descriptor comparisons, by choosing one label from each side for a negative slot. Therefore
\[
 r_S(t)\le 9P(t)+18m^2 .
\]
The three weights sum to six, giving (1). Choose \(H\) nearest to \(2N(\sqrt\lambda-1)\) in (1) to obtain (2). For the conditional limsup statement one may pass to a convergent subsequence because the distinct triple sums give \(\binom{m+2}{3}\le3N\). Each fixed label belongs to at most \(2\binom{m-1}{2}\) simple pairs per gap, by choosing its two partners and recovering the opposite triple. Consequently (2) also gives \(\Omega_\lambda(m)\) witnesses with mutually disjoint six-label supports among these three gaps.

## Spatial refinement and the unresolved step

Suppose \(m^3/N\to\lambda>0\), the rescaled labels converge weakly to \(\mu\), and \(k\ge2\) is fixed. If \(P(jh)=o(m^3)\) for \(1\le j<k\) and \(h=o(N)\), then
\[
 \frac{k\lambda}{2}\,(\mu*\mu*\widetilde\mu)\ \le\ dx
\]
as measures on the line. In fact \(N^{-1}\sum_{x\in S}\delta_{x/N}\) converges to \((\lambda/2)\mu*\mu*\widetilde\mu\) by signed uniqueness and the negligible repeated triples. All \(k\) translates have the same weak limit. Their total pairwise intersection is \(o(N)\) by the finite estimate for \(r_S\), so their sum is bounded against every nonnegative compactly supported continuous test by the full lattice count plus \(o(N)\). For uniformly distributed labels the signed density peaks at \(3/4\) at \(1/2\), as follows by convolving three unit intervals. Sparsity just at \(h,2h\) then gives \(\lambda\le8/9\).

W34's short-difference bounds concern pair sums and pair differences of the old labels. Its signed-correlation and shifted-energy estimates supply related representation identities and upper bounds. Here the additional constraint comes from testing four nearby translates of the proper signed sites against the same smoothed old-label count. Triple-sum uniqueness alone only forbids the zero gap. No argument here proves that all three nonzero gaps are sparse on a common step for arbitrary supercritical sets.
