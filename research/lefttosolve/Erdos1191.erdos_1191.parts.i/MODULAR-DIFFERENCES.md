# Difference multiples forced by a positive critical liminf

Let \(A\) be an infinite Sidon set of positive integers, \(A(x)=|A\cap[1,x]|\), and
\(L=\liminf_{x\to\infty} A(x)\sqrt{\log x/x}>0\).
Fix \(R\ge0\), and let \(D_{R,q}(t)\) count distinct positive differences \(b-a<t\) with \(R<a<b\), \(a,b\in A\), and \(q\mid b-a\). In the lower bound below we may further require \(b\le t\lfloor t^{1-2\alpha}\rfloor\). For every fixed \(0\le\alpha<1/2\),
\[
\liminf_{t\to\infty}\;\min_{1\le q\le t^\alpha}
   \frac qtD_{R,q}(t)\ \ge\ \frac{L^2}{8}\log(2-2\alpha).
\]
Here \(q,t\) are positive integers. The same inequality holds with \(b-a\le t\). The lower bound is conditional on \(L>0\).

## Finite inequality

Take \(0<c<L\). Removing the first \(R\) integers changes the normalized counting function by at most \(R\sqrt{\log x/x}\), which tends to zero. Hence the tail count at every sufficiently large integer \(x\) is at least \(c\sqrt{x/\log x}\).

Fix a sufficiently large integer \(t\ge6\) and any positive integer \(K\). Put \(f_0=0\) and \(f_j=\sqrt{jt/\log(jt)}\) for \(1\le j\le K\). Let \(b_j\) be the tail count in the bin \(((j-1)t,jt]\). For each \(j\), the first \(j\) bins contain at least \(cf_j\) points. Put \(v_j=f_j-f_{j-1}\). These increments are positive and nonincreasing. Indeed, for \(F(x)=\sqrt{x/\log x}\),
\[
 F'(x)=\frac{F(x)}{2x}(1-1/\log x),\qquad
 F''(x)=\frac{F(x)}{4x^2}(3/(\log x)^2-1).
\]
Thus \(F\) is increasing and concave on \([6,\infty)\), and \(tF'(t)\le F(t)=v_1\).

Write \(S_j=\sum_{i\le j}b_i\), and put \(v_{K+1}=0\). Summation by parts gives
\[
\sum_{j=1}^K v_j b_j
=\sum_{j=1}^K (v_j-v_{j+1})S_j
\ge c\sum_{j=1}^K (v_j-v_{j+1})f_j
=c\sum_{j=1}^K v_j^2 .
\]
Cauchy–Schwarz gives \(\sum b_j^2\ge c^2\sum v_j^2\). For real nonnegative bin counts satisfying only the prefix lower bounds, equality is possible at \(b_j=cv_j\).

Within bin \(j\), distribute its points into their \(q\) residue classes, of sizes \(b_{jr}\). There are \((\sum_r b_{jr}^2-b_j)/2\ge(b_j^2/q-b_j)/2\) same-class unordered pairs. Their positive differences are multiples of \(q\) below \(t\). Every pair across all these disjoint bins has a different difference by the Sidon property. Write \(D_{R,q}(t;X)\) for the count using only pairs with larger endpoint at most \(X\). Then
\[
  2qD_{R,q}(t;Kt)\ge c^2\sum_{j=1}^K v_j^2-qS_K. \tag{1}
\]
One can replace \(S_K\) on the right by \(\lceil cf_K\rceil\). For this purpose apply the same proof to the first \(\lceil cf_K\rceil\) tail points in the first \(K\) bins. Each prefix of the retained points has count \(\min(S_j,\lceil cf_K\rceil)\ge cf_j\). This finite strengthening removes the need for a separate finite Sidon counting bound.

## Uniform range of moduli

For \(K\ge2\), the monotonicity of \(F'\) gives \(v_j\ge tF'(jt)\) for \(j\ge2\). Consequently
\[
\begin{aligned}
\frac1t\sum_{j=1}^K v_j^2
&\ge \frac{(1-1/\log t)^2}{4}
       \sum_{j=2}^K\frac1{j\log(jt)}\\
&\ge \frac{(1-1/\log t)^2}{4}
 \log\!\left(\frac{\log((K+1)t)}{\log(2t)}\right).
\end{aligned}
\]
The second inequality follows by integrating the decreasing summand over \([2,K+1]\).

Set \(K=\lfloor t^{1-2\alpha}\rfloor\), which tends to infinity. Since \(\log K/\log t\to1-2\alpha\), the last expression tends to \(\frac14\log(2-2\alpha)\). Uniformly for positive \(q\le t^\alpha\),
\[
 \frac{q\lceil cf_K\rceil}{t}\le
      \frac{c}{\sqrt{\log(Kt)}}+t^{\alpha-1}\longrightarrow0 .
\]
Apply (1) with its trimmed endpoint, and let \(c\) increase to \(L\). This proves the claimed inequality even with the additional endpoint bound \(b\le t\lfloor t^{1-2\alpha}\rfloor\). For instance, for \(q\le t^{1/8}\), every fixed tail eventually realizes at least \(\bigl(c^2\log(7/4)/8-o(1)\bigr)t/q\) distinct positive multiples of \(q\) below \(t\).

## Feasibility for a sparse Sidon set

There are infinite Sidon sets whose positive differences represent every positive integer exactly once. The following elementary construction also ensures critical liminf zero. Begin with \(F=\{1\}\). At step \(k\), let \(d\) be the least missing positive difference, choose a sufficiently large integer \(X\), and append \(X,X+d\) to \(F\). Both families \(X-u\) and \(X+d-u\) for \(u\in F\) internally have distinct elements. An equality between the families would make \(d\) a difference in \(F\). Taking \(X>2\max F+2d\) makes these cross differences larger than \(d\) and all old differences. The new pair supplies \(d\). Iteration covers every positive difference because the least missing difference increases at each step. Choose \(X\) large enough that \(|F|\sqrt{\log(X-1)/(X-1)}<1/k\). At \(X-1\), the counting function of the final set still equals \(|F|\), proving zero critical liminf along this subsequence.

For this set, removing points up to a fixed \(R\) erases at most \(A(R)A(t+R)\) distinct differences below \(t\). By distinct positive differences, \(\binom{A(t+R)}2\le t+R\), so the loss is \(O_R(\sqrt t)\). Consequently for this genuine Sidon set and every \(\alpha<1/2\),
\[
\min_{1\le q\le t^\alpha}(q/t)D_{R,q}(t)\longrightarrow1.
\]
Every one of the modular tail capacities can thus be asymptotically saturated by a set with zero critical liminf. The finite localization \(b\le Kt\) in (1) retains information absent from the unrestricted difference sets \(D_{R,q}(t)\).

## Related registered step

The existing proof of R2.H1.R1.H1 treats the case of vanishing dyadic difference density under the regular-profile assumptions of that reduction. The bound above tracks differences divisible by each modulus up to a growing cutoff and bounds the locations of both endpoints. The remaining positive-density case in R2.H1.R1.H2 is still open in this argument. [Canonical proof of R2.H1.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/10541670a5cb479356a5889471413fa55335fef2/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R1.H1.lean)
