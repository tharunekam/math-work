# Exact criterion at a first failure of unweighted replacement

Write $x_d$ for the square-free maximum, $g_d$ for the odd-square maximum, and $N=2^{d-1}$ for $d\ge1$. For two labelled square-free graphs $A,B$ on the same $Q_d$, let $\mu(A\cap B)$ be the maximum matching size in their common-edge graph. All $2N$ base vertices, including isolates, are retained. Then
$$
x_{d+1}=\max_{A,B}\bigl(|E(A)|+|E(B)|+2N-\mu(A\cap B)\bigr).
$$
Every $Q_{d+1}$ graph splits into two such facets and vertical edges over a set $I$. Exactly the condition that $I$ is independent in $A\cap B$ prevents a vertical square. Conversely every independent $I$ gives a valid square-free completion. Its maximum size is $2N-\mu(A\cap B)$ by König’s theorem, since the common graph is bipartite.

Define $\delta(A)=g_d-|E(A)|$ and $b_d=g_{d+1}-2g_d-N$. The identical-facet checkerboard lift shows $b_d\ge0$. Therefore the exact test for a first bad dimension $d+1$, assuming $x_d=g_d$, is the existence of square-free facets $A,B$ for which
$$
 N-\mu(A\cap B)>\delta(A)+\delta(B)+b_d .
$$
In this setting both deficits on the right are nonnegative. Thus the Hall deficiency must pay for every missing horizontal edge in both facets, in addition to the improvement $b_d$ already allowed by optimal odd-square lifts. For $d=4^t$ the [field and Hall results](hall-replacement.md) give $b_d=0$ and certify the reverse inequality if the two facets are contained in possibly different spectral maximizers. In particular, a minimum-dimension failure cannot be found simply by pairing two spectral maximizers with an alternative vertical pattern.

There is a companion expression for the odd-square maximum. For fully frustrated horizontal signs $\sigma_0,\sigma_1$, the ratio is an unfrustrated signing, so it equals $\phi(x)\phi(y)$ on every base edge $xy$ for a vertex sign $\phi$, unique up to global negation. A vertical sign $u(x)$ yields a fully frustrated lift if and only if $u(x)u(y)=-\phi(x)\phi(y)$ on every base edge. Thus $u(x)=\pm(-1)^{|x|}\phi(x)$, and the better of these two lifts has
$$
 N+\frac12\left|\sum_{x\in Q_d}(-1)^{|x|}\phi(x)\right|
$$
positive vertical edges. Maximizing the sum of this quantity and the two positive horizontal edge counts gives $g_{d+1}$ exactly.

These identities reorganize the global problem without assigning an edge cost to each negative cycle separately. To prove the unweighted replacement conjecture inductively, an upper bound on the common matching deficiency is still needed for arbitrary square-free $A,B$. The fixed-signing criterion and the [checkerboard obstruction](stability-obstructions.md) do not supply it.

## An unconditional bound with a residual gap

At a first failure, write $\delta=\delta(A)+\delta(B)$ and $t=N-\mu(A\cap B)$ for the arbitrary facets in the test above. Glue their optimal vertical set of size $N+t$. Sum the sizes of the $2d$ coordinate $d$-facets cut out by fixing one of the *horizontal* coordinates. Each horizontal edge contributes $d-1$ times and each vertical edge contributes $d$ times. By minimality, each of the smaller-dimensional facets has at most $g_d$ edges. Consequently
$$
(d-1)(2g_d-\delta)+d(N+t)\le2d g_d,\qquad
t\le(1-1/d)\delta+2g_d/d-N .
$$
This is a bound for all square-free facet pairs under the stated smaller-dimensional hypothesis. It is a standard facet average, and has an additive gap from $t\le\delta+b_d$. A first failure requires both
$$
\delta+b_d<t\le \min\{N,(1-1/d)\delta+2g_d/d-N\}.
$$
For $d=4^t$, the upper bound exceeds the desired $\delta+b_d$ by $(N\sqrt d-\delta)/d$. This argument yields no contradiction throughout that remaining range.
