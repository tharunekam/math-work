# Optimal full-stage coefficient for a sum-free circle window

Start with the full Ruzsa CRT ruler of \(q-1\) labels modulo \(v=q(q-1)\). Place its \(k\) lifts in the larger circle of order \(D=kv\), for a fixed positive integer \(k\). Translate or rotate the lifts arbitrarily. Suppose a procedure selects marks with distinct labels, all in a phase window \(W\) for some multiplier \(s\), and the old set has size \(o(q)\). The phase lies in \(\mathbb R/\mathbb Z\) and its image has order \(L=D/\gcd(s,D)\).

Assume \(W\) is a union of \(J\) arcs, and \((W+W)\cap(a+W)=\varnothing\) for one protected old phase \(a\). The window, its components and its multiplier may depend on \(q\). Provided
\[
 J=o(L),\qquad J=o(\sqrt q),
\]
the count at a full-stage landmark \(Y=M+kv\), with \(M\ge0\), satisfies
\[
 \frac{A(Y)}{\sqrt Y}\le\frac{\min(1,k/3)}{\sqrt k}+o(1)\le\frac1{\sqrt3}+o(1).
\]
This bounds the landmark coefficient certified by this class of windows. `PhaseLift.md` approaches the bound with \(k=3\), one arc and a primitive multiplier. The claim concerns full-stage landmarks and requires separation of the entire continuous window; an exact exclusion only for the sampled residue classes is a different hypothesis.

Indeed \(U=W-a\) is sum-free. The one-dimensional torus sumset inequality gives \(\mu(U+U)\ge\min(1,2\mu(U))\) for normalized Lebesgue measure. Since the two sets are disjoint, \(\mu(W)\le1/3\). For finite unions of arcs one can also restrict \(U\) to the equally spaced grid of prime order \(p\), where \(U_p\) is sum-free in \(\mathbb Z/p\mathbb Z\). Cauchy–Davenport gives \(3|U_p|\le p+1\), and the grid fraction tends to \(\mu(U)\) as \(p\to\infty\). [Macbeath, *On measure of sum sets II. The sum-theorem for the torus*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/on-measure-of-sum-sets-ii-the-sumtheorem-for-the-torus/039DA8654C1923CC88F9C01373C4DFE9)

The multiset of phases of all \(k(q-1)\) lifts lives on a grid of \(L\) sites. Its Fourier coefficient at frequency \(a\) includes the geometric sum over lift indices \(j\). This sum vanishes unless the character is trivial on \(v\), in which case it equals \(k\). At any nonzero grid frequency the underlying character is nonprincipal on \(\mathbb Z/D\mathbb Z\) since the phase map is onto its image. When it factors modulo \(v\), the CRT ruler estimate in `PhaseLift.md` bounds the remaining sum by \(\sqrt q\). Every nonprincipal grid coefficient therefore has modulus at most \(k\sqrt q\), also after translating the lifts or their phases.

Fix \(0<\eta<1\). For an arc containing a grid interval \(I\) of \(l>0\) sites, take a grid interval \(H\) of \(d=\max(1,\lceil\eta l\rceil)\) sites and put \(E=I-H\), with \(|E|\le l+d-1\). The function \(f=1_E*1_H/d\) majorizes \(1_I\) and has total mass \(|E|\le(1+\eta)l\). Cauchy–Schwarz and Parseval give \(\sum_a|\widehat f(a)|\le L\sqrt{|E|/d}\le L\sqrt{1+1/\eta}\). Take a disjoint decomposition of \(W\) into at most \(J\) arcs. Their total grid length is \(L\mu(W)+O(J)\). Fourier inversion bounds the number of candidate lifts by
\[
 k(q-1)(1+\eta)\big(\mu(W)+O(J/L)\big)+kJ\sqrt q\sqrt{1+1/\eta}.
\]
Take the upper limit as \(q\to\infty\) and then let \(\eta\) decrease to zero. Label injectivity bounds the number independently by \(q-1\). Divide by \(\sqrt Y\ge\sqrt{kv}\) and use the old-set bound. The expression \(\min(1,k/3)/\sqrt k\) increases through \(k=3\) and decreases thereafter. In particular, two lifts and a phase of order comparable to \(q\) or larger can exceed their \(\sqrt2/3\) full-stage coefficient by a fixed amount only if the window has \(\gg\sqrt q\) components, or the continuous sum-free separation is replaced.


## Exact order of the intermediate valley

In the three-lift recursive construction in `PhaseLift.md`, take a stage with \(p\) old marks, prime \(q\asymp_\gamma p^2\) and CRT modulus \(v=q(q-1)\). For an interval \(I\) of \(l\le v/2\) sites, center it at an integer \(c\), so each site is within \(l/2\) of \(c\). Let \(J\) be any interval of \(l\) sites. The nonnegative convolution \((2/l)(1_J*1_{-J})(z-c)\) majorizes \(1_I(z)\), has total mass \(2l\), and its unnormalized Fourier coefficients have absolute sum \(2v\) by Parseval. Fourier inversion gives at most \(2(q-1)l/v+2\sqrt q\) ruler marks in \(I\). At \(x=p^3\) the interval in the large circle projects to one cyclic interval of at most \(p^3+1<v/2\) sites in the smaller circle. Label injectivity bounds the new marks by \(O_\gamma(p)\), and there are exactly \(p\) old marks. All later blocks lie above this cutoff, as established in `PhaseLift.md`. Combining this subsequence with the uniform floor gives
\[
 0 < \liminf_{x\to\infty} A(x)/x^{1/3} < \infty .
\]
