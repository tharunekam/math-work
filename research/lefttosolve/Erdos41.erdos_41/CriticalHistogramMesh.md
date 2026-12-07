# Ordered triple multiplicities at the critical residue scale

Let \(a_1,\dots,a_n\) be any list of residues modulo \(q\ge1\). Define \(R_r\) as the number of **ordered** triples of indices whose values sum to \(r\). Put \(\mu=n^3/q\) and \(\delta=\mu-6\lfloor\mu/6\rfloor\). Then
\[
 \sum_{r\bmod q}(R_r-\mu)^2
 \ \ge\ q\delta(6-\delta)-9n^2 .
\]
One may replace \(n^2\) by the actual number of cells in which \(R_r\) is not divisible by six. The argument applies to arbitrary modular lists and in particular to every affine image in the residue collision theorem.

For each residue count unordered triples with three distinct indices, exactly two distinct indices, and one distinct index. Denote the counts by \(U_r,D_r,E_r\), respectively. Their permutation orbits give the exact identity \(R_r=6U_r+3D_r+E_r\). There are \(n(n-1)\) multisets with a specified repeated index and a different remaining index, and there are \(n\) constant triples. At most \(n^2\) cells receive either kind. Modulo six, the mass in every other cell is zero.

Write \(L=\lfloor\mu/6\rfloor\). The quadratic \(P(v)=(v-6L)(v-6L-6)\) is nonnegative at every multiple of six. At all real arguments it is at least \(-9\), by completing the square. Summing gives \(\sum_rP(R_r)\ge-9n^2\). Expanding around the mean yields the exact relation
\[
 \sum_rP(R_r)=\sum_r(R_r-\mu)^2-q\delta(6-\delta).
\]

Consequently suppose \(n\to\infty\) and \(n^3/q\to\lambda\in(0,\infty)\). For the periodic continuous function \(g(x)=\{x\}_6(6-\{x\}_6)\), where the remainder lies in \([0,6)\), one has
\[
 \liminf\frac{1}{q\mu^2}\sum_r(R_r-\mu)^2\ \ge\ \frac{g(\lambda)}{\lambda^2}.
\]
This uses \(n^2/q\to0\). Vanishing relative root-mean-square error at this scale therefore requires \(\lambda\in6\mathbb N\). It is a necessary condition. In the range \(q=o(n^3)\) the mean tends to infinity, so the discrete spacing of six is compatible with the relative equidistribution in [AffineResidueCollisionMoments.md](AffineResidueCollisionMoments.md).

For all orders \(h\ge2\), set \(d=h!\), \(\mu_h=n^h/q\), and \(\delta_h=\mu_h-d\lfloor\mu_h/d\rfloor\). There are at most
\[
 B_{n,h}=\binom{n+h-1}{h}-\binom{n}{h}
\]
exceptional cells, since every multiset of \(h\) distinct indices has exactly \(d\) orderings. The same proof gives \(\sum_r(R_r-\mu_h)^2\ge q\delta_h(d-\delta_h)-(d^2/4)B_{n,h}\). For fixed \(h\), \(B_{n,h}=O_h(n^{h-1})\). At positive finite limiting mean, relative equidistribution requires the limit to be a multiple of \(h!\).

The integer normalization of the three-role inequality uses \(M=\sum_rR_r\), \(D=M-6qL\), and the left-hand-side energy \(\sum_r(qR_r-M)^2\). The bound after clearing denominators is \(qD(6q-D)\le\sum_r(qR_r-M)^2+9q^2\#\{r:6\nmid R_r\}\). The independent audit computes ordered modular sums by cyclic convolution, builds the three permutation types from unordered index multisets, and checks the denominator-free inequality for orders two through four.
