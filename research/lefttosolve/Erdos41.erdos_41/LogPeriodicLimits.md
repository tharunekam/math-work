# A restriction on periodically scaled limits of integer B₃ sets

An infinite set with unique triple sums might try to maintain its cubic counting rate by an oscillation on the logarithmic scale. The oscillation can persist at every scale without its amplitude tending to zero. The following argument excludes even such persistent profiles when their limiting counting measure has an absolutely continuous component. The proof expands on the signed-convolution approach already described in the [problem brief](https://lefttosolve.com/p/Erdos41.erdos_41/agent.txt). No originality claim is made.

## Theorem

Let \(A\subseteq\mathbb N\) have distinct unordered triple sums, repetitions allowed. Let \(T_j\to\infty\) and suppose the locally finite measures
\[
\mu_j=T_j^{-1/3}\sum_{a\in A}\delta_{a/T_j}
\]
converge vaguely on \([0,\infty)\) to a nonzero measure \(\mu\). If for some \(b>1\) one has \(\mu(bE)=b^{1/3}\mu(E)\) on Borel sets, then \(\mu\) is singular with respect to Lebesgue measure.

In particular there is no such set with
\[
 |A\cap[0,x]|=x^{1/3}P(\log_b x)+o(x^{1/3})
\]
for a positive, nonconstant or constant, locally absolutely continuous periodic function \(P\) of period one. The conclusion also holds if the Stieltjes measure of \(x^{1/3}P(\log_b x)\) merely has a nonzero absolutely continuous component and the profile is continuous.

## The discrete estimate that survives the limit

For a fixed height \(R\), the number \(m=|A\cap[0,RT]|\) satisfies \(\binom{m+2}{3}\le 3RT+1\). All multisets of three elements have distinct integer sums in that interval of length \(3RT\). Thus \(m=O_R(T^{1/3})\).

For reduced triples \(x,y,z\in A\), where \(z\notin\{x,y\}\), a value of \(x+y-z\) determines \(z\) and the unordered positive pair. Indeed an equality with another reduced triple gives equality of the multiset triples \(\{x,y,z'\}=\{x',y',z\}\). The exclusions force \(z=z'\), after which cancellation identifies the positive pair. Each integer therefore occurs at most twice as an ordered reduced signed sum. Among triples from \([0,RT]\), the discarded diagonals have at most \(2m^2\) choices. Their mass after division by \(T\) tends to zero.

For an open bounded interval \(J\), apply this count to \(J\) dilated by \(T_j\). Vague convergence of the threefold product on compact windows and the open-set lower semicontinuity bound give
\[
 \mu^{\otimes3}\{(x,y,z)\in[0,R)^3:x+y-z\in J\}\le 2|J|.
\]
Here \([0,R)\) is open in the relative half-line topology. Product convergence follows first on products of compactly supported continuous functions and then by their uniform density on compact windows. Sending \(R\) to infinity gives the same bound without truncation. The integer argument therefore bounds the total mass of the inverse image of \((-1,1)\) by four.

## Why an absolutely continuous part contradicts the bound

Suppose that part is nonzero. There exists a compact interval \(I=[u,v]\subset(0,\infty)\) with \(v<bu\) on which \(\mu\ge g(t)\,dt\) for some nonnegative, nonzero, bounded \(g\) supported in \(I\). To see this, cover the positive half-line by countably many intervals with this strict endpoint ratio, restrict the absolutely continuous density to one of positive mass, then truncate its values. Write
\[
 h(s)=\int_{\mathbb R}g(t)g(t+s)\,dt .
\]
Translation continuity in \(L^2\) gives continuity of \(h\) at zero, with \(h(0)>0\). Choose \(c,\varepsilon>0\) such that \(h(s)\ge c\) for \(|s|\le2\varepsilon\). The dilation law and \(\mu(I)>0\) imply \(\mu([0,\varepsilon])>0\): shrink \(I\) by a sufficiently large power of \(b\).

For each \(k\) with \(b^{-k}<\varepsilon\), consider triples with \(x\in b^k[0,\varepsilon]\), \(y,z\in b^kI\), and \(|x+y-z|<1\). After scaling down, the three measure factors together give \(b^k\). For each scaled \(x\in[0,\varepsilon]\), integrating the lower measures for \(y,z\) gives at least \(2c b^{-k}\): the difference ranges over an interval of that length within \([-2\varepsilon,2\varepsilon]\). Thus each level contributes at least \(2c\mu([0,\varepsilon])>0\). The possible ranges for \(y\) are disjoint between levels. Summing over \(k\) contradicts the preceding upper bound of four.

For the stated counting-function consequence, take \(T_j=b^j\). The limiting distribution function at each positive \(x\) is \(F(x)=x^{1/3}P(\log_b x)\), which extends continuously by zero at the origin. Monotonicity of the counting functions makes \(F\) nondecreasing. It satisfies \(F(bx)=b^{1/3}F(x)\). Local absolute continuity on positive compact intervals makes its nonzero Stieltjes measure absolutely continuous there, giving the contradiction.

## Scope

The result permits singular limiting measures. The registry brief describes a singular continuous model meeting signed-convolution capacity constraints. A full proof needs additional discrete information or an argument excluding every possible positive-critical-density sequence even when its limits are singular.
