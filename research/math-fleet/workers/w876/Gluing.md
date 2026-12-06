# One infinite Sidon set with a cube-root lower bound and square-root peaks

For every \(0<\gamma<1/3\) there is a recursively constructible Sidon set \(A\subseteq\mathbb N\) with

\[
  A(x)\gg_\gamma x^{1/3}\quad\text{for all sufficiently large }x,
  \qquad \limsup_{x\to\infty}\frac{A(x)}{\sqrt x}\ge\gamma .
\]

Here \(A(x)=|A\cap[1,x]|\). The same set satisfies both estimates. The proof uses finite Singer rulers, a rotation that guarantees a lower bound in every initial interval, and an interval of residues that separates old and new differences.

## Extending a finite prefix

Fix \(\gamma<\alpha<1/3\). Begin with ordinary representatives of a sufficiently large finite Singer ruler, translated to positive integers. Suppose the current set \(P\) has \(p\) points and largest point \(X\le Cp^2\), where \(C=4/\gamma^2\). Choose a sufficiently large constant \(K\) depending only on \(\gamma,\alpha\), and a prime \(Kp^2\le q\le2Kp^2\) by Bertrand's postulate. Put \(v=q^2+q+1\). A Singer ruler \(R\subset\mathbb Z/v\mathbb Z\) has \(q+1\) marks, and each nonzero residue is the difference of exactly one ordered pair. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

For each positive old difference \(h\), delete one endpoint of the ordered pair in \(R\) with difference \(h\pmod v\). Here \(0<h<v\) because \(X\le Cp^2\) and \(K>C\). At most \(\binom p2\) marks are removed. Every cyclic translate of the survivors is safe against all old positive differences, at every cyclic cut.

Among the ordinary representatives of the survivors, retain those whose residue modulo \(q\) is in a single cyclic interval of \(m=\lfloor\alpha q\rfloor\) sites. Choose the interval maximizing the count. Averaging over its \(q\) possible starts shows that the retained set \(S\) has size

\[
 s\ge \frac{m}{q}\left(q+1-\binom p2\right)>\gamma q.
\]

For the strict inequality choose \(K\) with \(\alpha(1-1/(2K))>\gamma\) and take the initial order sufficiently large.

Rotate \(S\) modulo \(v\) so every prefix of \(L\) sites has at least \(sL/v\) marks, simultaneously for all \(0\le L\le v\). To do this, let \(F(t)=\sum_{0\le z<t}(1_S(z)-s/v)\), and begin at a site \(t\) minimizing \(F(t)\). The total of the increments over one period is zero, so every forward partial sum from \(t\) is nonnegative. Denote the rotated ordinary representatives by \(S'\).

Because \(v\equiv1\pmod q\), a rotated mark has residue \(z-t\) or \(z-t+1\) modulo \(q\). Thus the residues of \(S'\) lie in one cyclic interval of at most \(m+1\) sites. Choose an integer \(M>3X\) translating that interval into an ordinary interval centered at \(q/2\) to within one site. The residue of \(M\) can be specified freely, so \(M\le3X+q\). Add the block \(B=M+S'\).

Write \(\delta=(1-3\alpha)/2>0\). For \(b_1,b_2,b_3\in B\), the ordinary sum of their centered representative residues, with signs \(+,+,-\), lies between \(\delta q-O(1)\) and \((1-\delta)q+O(1)\). Choose \(K>2C/\delta\) and the initial order large enough that these numbers lie strictly between \(X\) and \(q\). Therefore \(b_1+b_2-b_3\) cannot be an old point.

The positive internal differences of \(P\) and \(B\) are separately unique and are disjoint by the endpoint deletions. A mixed difference \(b-a\), with \(a\in P\), exceeds the old diameter because \(M>3X\). It cannot equal a new internal difference, by the preceding residue calculation. Equality between two mixed differences would force a common internal difference unless both ordered pairs agree. Thus \(P\cup B\) is Sidon.

The new landmark \(Y=M+v\) satisfies \(Y=q^2+O_\gamma(q)\). The new maximum is less than \(Y\), and the new cardinality exceeds \(\gamma q\), so \(Y\le C|P\cup B|^2\) as required for the next stage. All choices are finite searches and ties may be resolved lexicographically.

For a residue set \(T\subset\mathbb Z/q\mathbb Z\), requiring \(2T-T\) to avoid even one prescribed residue forces \(3|T|-2<q\). Indeed two applications of the Cauchy–Davenport theorem give \(|2T-T|\ge\min(q,3|T|-2)\). Thus an interval of asymptotic length just under \(q/3\) approaches the largest possible *residue-set size* for this separation condition. The count of retained ruler coordinates can depend on how their residues are distributed.

## All cutoffs, peaks, and the intervening valleys

The successive landmarks tend to infinity. Between the previous landmark and \(Y\), for \(x\le p^3\) all old points are available, giving \(A(x)\ge p\ge x^{1/3}\). For \(p^3\le x\le Y\), we have \(M=O_\gamma(p^2)=o(p^3)\). Applying the rotation estimate to a prefix of \(\lfloor x-M\rfloor\) sites gives

\[
 A(x)\gg_\gamma \frac{x}{q}\gg_\gamma\frac{x}{p^2}\ge x^{1/3}.
\]

At the landmark, \(A(Y)\ge s>\gamma q\) and \(\sqrt Y/q\to1\). For each fixed \(c>0\), the same lower bound \(A(x)\gg_\gamma x/q\) gives \(A(x)\gg_\gamma \sqrt{x}/(\log x)^c\) throughout \(Y/(\log Y)^{2c}\le x\le Y\) for all sufficiently large stages. These terminal windows contain \(2c\log_2\log Y+O(1)\) dyadic levels.

At \(x=p^3\), the chosen block is contained in a translate of a full Singer ruler. The harmonic Fourier discrepancy bound from `SingerTowers.md` bounds the number of new points up to \(x\) by

\[
 \frac{(q+1)(p^3+1)}{v}+\sqrt q(1+\log v)=O_\gamma(p\log p).
\]

All later blocks begin beyond this cutoff. Indeed the current block has more than \(\gamma q\) points with distinct ordinary positive differences, so its diameter is at least \(\binom{s}{2}\gg_\gamma q^2\gg p^3\). Adding the \(p\) old points preserves the upper estimate. Thus at these recurring cutoffs the constructed set has \(A(x)=O_\gamma(x^{1/3}\log x)\). Its normalized logarithmic square-root liminf is zero for every fixed \(c>0\).

Krückeberg obtained a square-root subsequence constant of \(1/\sqrt2\). Ruzsa and Cilleruelo obtained the stronger uniform exponent \(\sqrt2-1+o(1)\) by other methods. These benchmarks concern separate growth estimates. For every infinite Sidon set the classical Erdős bound supplies an unbounded sequence with \(A(x)\ll\sqrt{x/\log x}\), which rules out a positive logarithmic square-root liminf for \(c<1/2\). The general existence question for some \(c\ge1/2\) remains open. The construction here gives a single quantified oscillation profile and makes no priority claim. [Ruzsa’s survey, pp. 5–6](https://doi.org/10.1112/jlms.70702) [Cilleruelo’s construction](https://doi.org/10.1016/j.aim.2014.01.011) [Erdős problem 1191](https://www.erdosproblems.com/1191)
