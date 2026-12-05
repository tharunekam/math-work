# Degree bounds from the outmap on finite faces

Use the parity orientation of *local_sink_repair.md*. Write \(D=2d_H-n\), \(Y_i=(-1)^{O_i(x)}\) for a uniform vertex, and \(Z=\sum_iY_i\). Pointwise \(|D|=|Z|\). A face is a USO when it and every one of its subfaces have unique sinks. This convention matters when counting defective four-faces.

If every face of dimension at most \(a\) has one sink, the outmap bits are \(a\)-wise independent unbiased bits. In fact, fix \(a\) free variables and an assignment to the others. The outmap restricted to those coordinates is a bijection on the face: counting sinks over the subfaces of each dimension gives uniformity by inclusion-exclusion, as in *local_sink_repair.md*. The same argument works with fewer coordinates and after any freezing. A genuine USO therefore satisfies the exact finite upper bound
\[
 |2p-1|=|\mathbb E D|/n \ \le\ \mathbb E|Z|/n
 = 2^{1-n}{n-1\choose\lfloor(n-1)/2\rfloor}.
\]
The equality on the right follows by telescoping the symmetric binomial sum using \((n-2j){n\choose j}=n({n-1\choose j}-{n-1\choose j-1})\). No attainment in the class of USOs is asserted. The outmap characterization goes back to [Szabó and Welzl](https://page.mi.fu-berlin.de/szabo/PDF/uso.pdf).

The same asymptotic constant holds whenever \(n\to\infty\) and \(a\to\infty\), even for graphs far from all global USOs:
\[
 \limsup \sqrt n\,|2p-1|\le\sqrt{2/\pi}.
\]
For each fixed integer moment order, all sufficiently large \(Z/\sqrt n\) have exactly the independent-sign moment. The independent-sign moments converge to Gaussian moments by expansion (odd products vanish; in an even order \(2q\) only \(q\) distinct pairs contribute asymptotically). The normal distribution is determined by its moments. Tightness follows from the common second moment 1, and higher even moments control uniform integrability for each moment. The resulting weak convergence to a standard normal and the second moment bound imply convergence of the first absolute moment.

**Six free coordinates already improve the constant.** For \(a\ge6\), put \(W=Z^2/n\). Its first three moments tend to \(1,3,15\) as \(n\to\infty\); this also follows from \(a\)-wise independence. Let \(s=3-\sqrt6\), \(t=3+\sqrt6\) and \(u=(1+\sqrt{2/3})/2\). The law assigning probabilities \(u,1-u\) to \(s,t\) has these same three moments. Indeed its mean is 1 and its support satisfies \(w^2=6w-3\). The cubic Hermite interpolant to \(\sqrt w\) and its derivative at \(s,t\) majorizes \(\sqrt w\) for \(w\ge0\). For \(w>0\) the Hermite error is \((w-s)^2(w-t)^2 f^{(4)}(\xi)/24\le0\), and at zero use continuity. Therefore
\[
 \limsup\sqrt n\,|2p-1|\le u\sqrt{s}+(1-u)\sqrt{t}<0.889.
\]
This is strictly below the constant 1 in the general covered-square bound. No assumption on input degree or circuit description is used.

**A forced four-face defect at regular covered equality.** Suppose \(n\ge4\), \(H\) is square-free and covered, and \(D(x)=\sqrt n\) at every vertex. For a square, the sum over its four corners of the product of the two signed edge indicators is \(-4\) for an opposite-only square and zero for all other covered square-free types. Expanding \(D^2\) and using \(\mathbb E D^2=n\) forces zero opposite-only squares. Every two-face is then a USO, so the \(Y_i\) are pairwise unbiased and independent.

In the expansion of the fourth moment, odd multiplicities supported on precisely two axes average to zero. Consequently
\[
 n^2=\mathbb E Z^4=3n^2-2n+
      24\sum_{|S|=4}\mathbb E\prod_{i\in S}Y_i .
\]
The sum of the four-bit moments is \(-n(n-1)/12\). An \(S\)-face that is a USO has uniform projected outmap, so its conditional four-bit moment vanishes. On any other face the absolute moment is at most one. Thus the fraction of geometric four-faces whose restriction fails to be a USO is at least
\[
 \frac{n(n-1)}{12{n\choose4}}=\frac{2}{(n-2)(n-3)}.
\]
If \(\delta_j\) denotes the fraction of \(j\)-faces that themselves have a number of sinks different from one, pairwise local uniqueness and a union bound inside the four-face give \(8\delta_3+\delta_4\ge2/((n-2)(n-3))\). The root theorem concerns arbitrary square-free graphs and has no local unique-sink premise.
