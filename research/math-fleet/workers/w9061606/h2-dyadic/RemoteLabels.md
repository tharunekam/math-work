# A density obstruction on the values of the endpoint code

Let \(b\) satisfy the exact consistency condition of Erdős 1191(i), `R2.H1.R3.H1.R1.H2`. Write \(E\) for its marks and \(F(x)=|E\cap[1,x]|\). Suppose its normalized means eventually lie in a bounded positive band. The reverse estimate in `ReverseProfile.md` gives constants \(0<a\le A\) and \(X_0\) for which

\[
 a\sqrt{x/\log x}\le F(x)\le A\sqrt{x/\log x}\qquad(x\ge X_0).
\]

For **every** fixed \(1<\alpha<\beta<2\), a positive lower fraction of labels \(d\) must satisfy \(d^\alpha<b(d)<d^\beta\). Thus failure of this density condition at even one open interval proves the H2 dichotomy for that code. In particular, any consistent code whose positive cells have a common limiting growth exponent \(\log b(d)/\log d\) satisfies H2. The same exclusion applies when a single exponent describes the positive cells outside a label set of zero natural density. This density-qualified conclusion matters because for any infinite consistent code and any fixed mark x, arbitrarily large later marks y already force b(y−x)=x. The argument leaves open codes that distribute their growth exponents throughout the required interval.

## Finite block count

For a positive integer \(G\), let \(E_i\) be pairwise disjoint finite sets of marks, each of diameter at most \(G\), all in a set \(W\). Put \(q_i=|E_i|\), \(t=\sum_iq_i\), and \(D=\{1\le d\le G:b(d)\in W\}\). Every increasing pair within a block has an actual label in \(D\). This map is injective, including across blocks, since its lower endpoint is exactly \(b(d)\). It follows that

\[
 \sum_i q_i^2\le t+2|D|,\qquad t^2\le(\#\text{blocks})(t+2|D|).
\]

`Erdos1191.RemoteLabels.block_budget` formally proves both inequalities from the original consistency law. The second is finite Cauchy–Schwarz. These counts localize the short-gap argument to named values of \(b\); the use of a short-gap reserve derives from the earlier Sidon reductions.

## Positive density in every remote exponent interval

Define the triangularly weighted count

\[
 T_{\alpha,\beta}(G)=\sum_{\substack{1\le d\le G\\G^\alpha<b(d)\le G^\beta}}(1-d/G).
\]

Choose a fixed \(\lambda>1\) with \(c_\lambda=a\sqrt{\lambda/2}-A>0\). For sufficiently large \(X\), \(\log(\lambda X)\le2\log X\), so \(F(\lambda X)-F(X)\ge c_\lambda\sqrt{X/\log X}\).

Consider the complete consecutive annuli \((X_j,\lambda X_j]\) with \(X_j=G^\alpha\lambda^j\) and \(\lambda X_j\le G^\beta\). For each of the \(G\) possible integer shifts, partition the integer line into half-open bins of length \(G\), then intersect each bin with each annulus. An annulus meets at most \((\lambda-1)X_j/G+2\) bins. If it contains \(m_j\) marks and meets \(r_j\) bins, the number of pairs in common bins in that annulus is at least \((m_j^2/r_j-m_j)/2\). This estimate holds for each grid shift. Pairs from distinct annuli have distinct labels. Two marks at distance \(d<G\) share a bin for exactly \(G-d\) of the shifts. Averaging the pair count over shifts therefore gives a lower bound for \(T_{\alpha,\beta}(G)\).

Uniformly over these annuli, \(X_j/G\ge G^{\alpha-1}\to\infty\). The losses \(\sum_j m_j/2\) total at most \(F(G^\beta)/2=o(G)\), since \(\beta<2\). Consequently

\[
 \liminf_{G\to\infty} \frac{T_{\alpha,\beta}(G)}G
 \ge \frac{c_\lambda^2}{2(\lambda-1)\log\lambda}\log(\beta/\alpha)>0.
\]

Here \(\sum_j1/\log X_j\to\log(\beta/\alpha)/\log\lambda\), by the Riemann sum for \(1/u\) on \([\alpha,\beta]\). The number of labels meeting the same condition is at least \(T_{\alpha,\beta}(G)\).

To convert from powers of the cutoff \(G\) to powers of the labels themselves, choose an inner interval \((\alpha',\beta')\) with \(\alpha<\alpha'<\beta'<\beta\). The result just proved gives at least \(\delta G\) suitable labels \(d\le G\) for all sufficiently large \(G\). Discard the fewer than \(\delta G/2\) labels below \(\delta G/2\). Uniformly on the survivors \(\log d/\log G\to1\), so eventually \(d^\alpha<b(d)<d^\beta\). This proves positive lower natural density in the requested band. Taking successively narrower inner intervals gives every exponent in \([1,2]\) as a subsequential limit of \(\log b(d)/\log d\) on positive cells.

## Constant in the convergent case

If \(S(N)/N\to\mu>0\), the inverse formula gives \(F(x)\sim\sqrt{\mu x/\log x}\). At fixed \(\lambda>1\) this replaces the crude lower coefficient \(c_\lambda\) by \(\sqrt\mu(\sqrt\lambda-1)+o(1)\) uniformly across the annuli. After first taking the limit in \(G\), take \(\lambda\downarrow1\) to obtain

\[
 \liminf_{G\to\infty}\frac{T_{\alpha,\beta}(G)}G\ge
 \frac{\mu}{8}\log(\beta/\alpha).
\]

The full triangular weight is \((G-1)/2\), giving a fraction at least \((\mu/4)\log(\beta/\alpha)\). In particular this elementary method recovers \(\mu\le4/\log2\) by letting \(\alpha\downarrow1,\beta\uparrow2\). No claim of optimality or priority for this numerical constant is made. The finite block inequality is kernel-checked. The shift averaging and limiting statements are the mathematical proof above.
