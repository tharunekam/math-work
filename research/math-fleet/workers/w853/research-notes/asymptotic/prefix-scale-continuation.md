# Uniform row overlap and a prefix bound for the scale derivative

Let \(A(t)\) interpolate linearly from the natural path distance matrix \(D\) to the distance bands in any permuted order, and let \(u\) symmetrically scale \(A(t)\) to a doubly stochastic matrix \(S\). Set \(\delta_d=f(d)-d,\ L=\sum_d\delta_d^2\). The following bounds hold with no regularity assumption on the permutation.

## Row overlap

In the natural matrix and its permuted endpoint, a given row has at most one zero and at most two copies of any positive integer. Consequently the sum of any \(k\) entries is at least \(\lfloor k^2/4\rfloor\) (the multiset \(0,1,1,2,2,\ldots\) attains this). The same inequality holds along the interpolation by linearity for each fixed subset. Partition the columns according to which of two rows is smaller at that column. If the parts have sizes \(k,n-k\), their two lower bounds sum to at least \((n^2-4)/8\), since \(\lfloor k^2/4\rfloor\ge(k^2-1)/4\). Thus
\[
  \sum_j\min(S_{ij},S_{i'j})\ \ge\ (\min u)^2 (n^2-4)/8 .
\]
This avoids paying any displacement penalty to bound overlap.

## A prefix estimate

Let \(P_k=\sum_{d=1}^k\delta_d\), extend by linear interpolation, and use \(P_0=P_{n-1}=0\). Each \(P_k\ge0\), since the sum of any \(k\) distinct positive labels is at least that of the first \(k\). The exact identities are \(\int P=\sum P_k=L/2\) and \(\int(P')^2=L\), using \(\sum d\delta_d=-L/2\). The total variation of \(P^{3/2}\) is at least twice its maximum. The chain rule on the linear intervals and Cauchy–Schwarz give
\[
  2\max P^{3/2}\le\frac32\int\sqrt P |P'|
  \le\frac{3}{2\sqrt 2}L,\qquad \max P\le(9/32)^{1/3}L^{2/3}.
\]

Assume \(l/n\le u_i\le m/n\) and \(n^2\max|\Delta u|\le D_1\). The forcing in the log-scale derivative equation \((I+S)(\log u)'=-y\) is \(y_i=u_i\sum_d\delta_d c_d\), where \(c_d=u_{i-d}+u_{i+d}\) and off-grid terms are zero. In \(c_d-c_{d+1}\), each surviving neighbor costs at most \(D_1/n^2\), and at most two jumps over the whole band range have a further cost \(m/n\) each. Summation by parts therefore gives
\[
  \|y\|_\infty \le mD_1L/n^3 +2m^2(9/32)^{1/3}L^{2/3}/n^2 .
\]
For overlap \(\beta\), the stochastic matrix contracts oscillation by \(1-\beta\). Solving on the centered subspace by the alternating series and handling the constant component gives \(\|(I+S)^{-1}\|_\infty\le 1/2+2/\beta\le41\) at \(\beta\ge1/20\).

For all \(n\ge2^{24}\), \(L\le30n^2\), continue while \(\|\log(u/u(0))\|_\infty\le1/10\). The natural bounds give \(l=.67,m=2.95\). The overlap above is at least \(1/20\). The adjacent difference of \(1/u_i=\sum_jA_{ij}u_j\), shifting the perturbation to the neighboring \(u\)'s and keeping the two boundary terms, gives \(D_1\le 3m^3/(1-\sqrt{2}m^2\sqrt{30/n})<79\). The forcing estimate times 41 is strictly below \(0.087\) throughout, so the continuation always closes. At \(n\ge2^{26}\) one may use \(D_1=78\). All constants in this paragraph are rounded outwards.

## The naturally scaled permanent below \(3.6\,n!/n^n\)

The Gaussian computation in natural-scaling-and-gaussian-bound.md applies already for \(n\ge2^{17}\). For \(S_0\), the natural minimum scale \(3/(4n)\) and the row overlap bound give overlap \(>7/100\), so \(B_0=J-S_0\succeq0\) has operator norm at most \(93/100\). Retain trace 1 and diagonal \(1/n\). In the good region use \(R\ge63n/64\), \(\max|Z_i|^2\le1/256\), \(c=n/R\), and \(\epsilon=1/256\). Since \(c^2/[2(1-c/256)]<1\), the same logarithm estimate applies. For \(0\le\lambda\le.93\) the Gaussian determinant factor satisfies \(1-2\epsilon\lambda-(c^2-\epsilon^2)\lambda^2\ge1-.969\lambda\). Convexity of the negative logarithm bounds the product by \((100000/9883)^{50/93}<7/2\). The tilted Gaussian normalizer is at most \((100/7)^{100/93}<18\) and its coordinate variances at most \(15/n\). Thus the two exceptional contributions are bounded by \(18n e^{-n/3840}\) and \(18e^{-(3/256)^2n/2}\). Both decrease for \(n\ge2^{17}\) and their sum at \(2^{17}\) is below \(1/10\). This yields the claimed \(18/5\) bound independently of the still separate cofactor estimate for small displacements.
