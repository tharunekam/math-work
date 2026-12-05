# Exact finite extrema for the signed square objective

Let \(n\ge2\), let \(p\) be the edge density of a square-free subgraph of \(Q_n\), and let \(s\) be its empty-square fraction minus its opposite-only two-edge-square fraction. The identities and normalization come from *signed_square_prices.md*. For every real \(\lambda\),
\[
\min_{G\subseteq Q_n,\;C_4\text{-free}}(p+\lambda s)
=\min_{r=0,\ldots,\lfloor n/2\rfloor}
\left[\frac rn+\lambda\,\frac{(2r-n)^2-n}{n(n-1)}\right].
\]
For positive \(\lambda\), take the nearest integer to \(n/2-(n-1)/(8\lambda)\) in the indicated range, with either choice at a tie. For \(\lambda\le0\) the empty graph minimizes the objective. For every \(\lambda\), equality holds precisely when every vertex degree minimizes the scalar expression.

**Lower bound.** The quantity being minimized is exactly the vertex average of the expression in brackets evaluated at the vertex degree. For \(r>n/2\), reflecting to \(n-r\) strictly lowers the linear term and preserves the square term. Thus the stated scalar minimum is a lower bound for every admissible graph.

**Attaining every needed degree.** Designate \(r\) disjoint coordinate pairs. On each pair retain the first direction when the parity of all bits outside that pair is even, and the second direction when it is odd. Keep the remaining directions empty. The selection in a pair is constant along its own two directions. Every vertex has exactly \(r\) incident edges. A square in one pair cannot have both directions, and flipping either bit of a different designated pair reverses the selection in the first pair. This gives a square-free \(r\)-regular graph for each \(2r\le n\). Its constant degree realizes the scalar lower bound.

Passing to the limiting feasible set \(K\) of *signed_square_prices.md*, this proves its **exact lower boundary** on \(0\le p\le1/2\):
\[
  \min\{s:(p,s)\in K\}=(1-2p)^2 .
\]
Use the construction at \(r=\lfloor pn\rfloor\); Jensen gives the reverse inequality. Mixing the empty graph with the half-density balanced point gives the chord \(s=1-2p\), so every point between this chord and the parabola also occurs as a limit of individual graphs. Globally
\[
\min_K(p+\lambda s)=
\begin{cases}
\lambda & \lambda\le 1/4,\\
1/2-1/(16\lambda)&\lambda\ge1/4 .
\end{cases}
\]
For \(\lambda\ge0\) minimize \(p+\lambda(2p-1)^2\); any \(p>1/2\) has cost at least \(1/2\). For negative prices, \(p\ge0\) and \(s\le1\), with equality in the resulting cost bound at the empty graph.

This same choice gives the lower boundary for the **unsigned empty-square fraction** on \(0\le p\le1/2\). Put \(t=n-2r\). A pair of inactive axes always gives an empty square. An active axis and an inactive axis give a singleton, because flipping the inactive bit changes the pair's selection. The \(r\) within-pair direction choices give two opposite sides, and two axes in different active pairs give two adjacent sides. Hence the exact empty and opposite fractions are \(\binom{t}{2}/\binom n2\) and \(r/\binom n2\), respectively. No square in this family contains three edges. In the limit the first fraction tends to \((1-2p)^2\) and the second to zero. The signed lower bound gives the matching lower bound on unsigned vacancy for every convergent sequence of square-free graphs of density tending to \(p\).

## Minimum signed imbalance at a fixed number of edges

For \(n\ge3\), the formula extends to **every individual edge count** \(0\le m\le(\lfloor n/2\rfloor+1)2^{n-1}\), including some densities strictly above half. Put \(b=2^{n-1}\), \(d=\lfloor m/b\rfloor\) and \(\theta=m/b-d\). The minimum over square-free graphs with exactly \(m\) edges is
\[
 s_{\min}(n,m)=
 \frac{(1-\theta)(2d-n)^2+\theta(2d+2-n)^2-n}{n(n-1)} .
\]
For \(n=2\) the same statement holds through \(m=2\). At an integer endpoint the second term has coefficient zero.

The graph from the seed extension below is \(D\)-regular with \(D=\lfloor n/2\rfloor+1\). A regular bipartite graph of positive degree has a perfect matching by Hall's theorem, as counting the edges out of a set in one shore bounds its size by its neighborhood size. Iterating partitions the graph into \(D\) disjoint perfect matchings. Retain \(d\) whole matchings and any \(m-db\) edges of the next, omitting this last step at the endpoint. Exactly \(2(m-db)\) vertices then have degree \(d+1\) and the others degree \(d\). The graph remains square-free as a subgraph. For every integer \(j\), \((j-d)(j-d-1)\ge0\); hence the secant joining the values of \((2j-n)^2\) at \(d,d+1\) is a global lower bound at every integer degree. Averaging it gives the claimed optimum. Equality holds exactly when all degrees are \(d\) or \(d+1\). The paired construction at degree one supplies the stated \(Q_2\) range.

## The maximization direction at large positive prices

Write \(L_n(\lambda)=\max_G(p-\lambda s)\). In even dimensions \(n\ge4\),
\[
L_n(\lambda)=\frac12+\frac{\lambda}{n-1}+
 \max\left(0,\frac1n-\frac{4\lambda}{n(n-1)}\right)
 \qquad\left(\lambda\ge\frac{n-1}{12}\right).
\]
In odd dimensions \(n\ge3\),
\[
 L_n(\lambda)=\frac{n+1}{2n}+\frac{\lambda}{n}
 \qquad\left(\lambda\ge\frac{n-1}{8}\right).
\]
These finite formulas optimize over all square-free subgraphs. The dimension-dependent price range leaves the unrestricted edge maximum at \(\lambda=0\) open.

To verify them, maximize the degree expression \(F(r)=r/n-\lambda((2r-n)^2-n)/(n(n-1))\). Its consecutive difference is
\[
 F(r+1)-F(r)=\frac1n-\frac{4\lambda(2r+1-n)}{n(n-1)} .
\]
In the even range above, a maximum occurs at \(r=n/2\) or \(r=n/2+1\). In the odd range it occurs at \(r=(n+1)/2\). A \(Q_3\) seed of degree two is the cube minus matching mask 0xc3, and a \(Q_4\) seed of degree three is the cube minus matching mask 0x18241881. Masks use the axis-major, compressed lower-endpoint convention of the replay. In each seed every square meets the deleted matching, as the endpoint replay checks.

A square-free \(d\)-regular graph in \(Q_a\) extends to a square-free \((d+b)\)-regular graph in \(Q_{a+2b}\). Keep each old direction independent of the new bits. Partition the new directions into pairs and select one direction per pair by the parity of all bits outside that pair. Flipping an old bit reverses every new pair choice, ruling out a full old–new square. Within new directions the same two cases as above apply, and old–old faces retain their original edges. The two seeds and this extension attain every degree needed for the displayed maxima. The formula also gives the exact minimum signed imbalance for finite \(Q_n\): it is \(-1/(n-1)\) for even \(n\) and \(-1/n\) for odd \(n\). This last conclusion follows directly by minimizing the integer squared deviation and using the low-degree construction.

The reproducible script *square_price_extrema.py* checks the seeds, the regular constructions and both formulas against exhaustive enumeration in dimension three. The written equalities use the canonical signed moment. A kernel check of that moment is tracked separately on the worker branch.
