# Critical Euler approximants and finite-strength atoms on both sides

Let \(R=\prod_p(1-1/p)^{B_p}\), for independent bits \(\Pr(B_p=1)=1/p\). Write \(F\) for its continuous distribution function and \(r_m=\varphi(m)/m\) for squarefree \(m\). All logarithms are natural. A physical blowup at \(x\) of radius \(h\) sends a measure \(\sigma\) to \(h^{-1}\sigma(x+h\,du)\).

**Directional necessity.** If \(F\) has a finite derivative on one side of \(0<x<1\), then along every sequence \(m\to\infty\) with \(r_m\to x\) strictly on that side,
\[
            \varphi(m)\log m\,|r_m-x|\longrightarrow\infty. \tag{1}
\]
In fact, for every real trial slope \(d\), write \(g=|r_m-x|>0\), \(\epsilon=\operatorname{sign}(r_m-x)\), \(Z=\max(m\log m,g^{-1})\). Along any such sequence,
\[
 \sup_{0\le t\le2g}|F(x+\epsilon t)-F(x)-\epsilon dt|
       \ \ge\ \frac{e^{-\gamma}+o(1)}{2\varphi(m)\log Z}. \tag{2}
\]
Thus the critical case of a bounded, positive approximation constant already excludes a finite directional derivative.

**A critical construction.** In every interior open interval there is a compact set \(K\) and a probability \(\nu\) on it satisfying, for all sufficiently small intervals \(J\),
\[
 \nu(J)\le |J|\exp\{C(\log\log(1/|J|))^2\}. \tag{3}
\]
In particular \(\dim_H K=1\). Each \(x\in K\) is the limit of a path of squarefree anchors \(m_i\). There is an even integer \(g_0\ge2\), bounded by an absolute constant, and a subsequence of the common radii \(h_i=1/(\varphi(m_i)\log m_i)\) along which the physical blowups contain **two disjoint ordinary prefix submeasures** converging weakly to
\[
      e^{-\gamma}\delta_x,\qquad e^{-\gamma}\delta_{x(1-2g_0)}. \tag{4}
\]
Here both locations are in the rescaled coordinate \((R-x)/h_i\). Each point fails to have a finite derivative on either side. The submeasures themselves have finite nonzero mass in physical units. Other cylinders can contribute further mass, and local boundedness of the complete blowups is not asserted.

For \(\nu\)-almost every such \(x\), all sufficiently large squarefree \(n\) satisfy
\[
 |r_n-x|>n^{-1}\exp[-C'(\log\log n)^2], \tag{5}
\]
for a fixed \(C'>C\) taken sufficiently large. Both one-sided approximation exponents \(\limsup[-\log|r_n-x|]/\log n\) equal one. Every path point is irrational. The two-sided conclusion occurs at the boundary of the denominator-power exponent.

## Directional remainder

Pin all bits through \(Z\) to the support of \(m\). This event has probability \(V(Z)/\varphi(m)\), where \(V(Z)=\prod_{p\le Z}(1-1/p)\sim e^{-\gamma}/\log Z\). Independently, the expected loss from \(r_m\) due to the remaining bits is \(O(1/(Z\log Z))\), since it is at most \(\sum_{p>Z}1/p^2\) in expectation. Take
\[
 w=\min\{g/\sqrt{\log Z},\ 1/(\varphi(m)\log Z\sqrt{\log m})\}.
\]
The expected loss divided by \(w\) is \(O(1/\sqrt{\log Z}+1/\sqrt{\log m})\) since \(Zg\ge1\) and \(Z\ge m\log m\). Markov places \(1-o(1)\) of the cylinder in \([r_m-w,r_m]\). Both endpoints lie on the chosen side within \(2g\) of \(x\), for either sign. Its affine increment has magnitude \(|d|w=o(1/(\varphi(m)\log Z))\). The difference of the remainder at its two endpoints proves (2). If (1) fails, take a subsequence with \(g\ll1/(m\log m)\), using \(\varphi(m)/m\to x>0\). Since \(u\log(1/u)\) increases near 0, \(mg\log(1/g)\) is bounded there; \(mg\log(m\log m)\) is also bounded. Then the right side of (2) is \(\gg g\), contradicting a finite directional derivative.

## Bounded-gap critical tree

Take any interior open interval and a compact subinterval of positive length in it. The finite squarefree ratios are dense: after clearing any chosen initial primes, the successive small positive jumps \(-\log(1-1/p)\) tend to zero and their sum diverges; one can cross a prescribed positive logarithmic target within any fixed tolerance. An additional arbitrarily large prime makes the seed \(b\) arbitrarily large while preserving membership in the open interval. Choose the seed in its interior with a fixed margin and \(r_b\ge2a>0\). For each parent \(m\), set \(Q=\varphi(m)\log m\). Choose as next prime \(p\) the larger of a bounded-gap pair \(q<p\) in
\[
                  [Q,Q+Q/\log Q], \qquad 2\le p-q\le D. \tag{6}
\]
There are \(\gg Q/(\log Q)^A\) such distinct \(p\), with absolute fixed \(A,D\). This follows from Alweiss–Luo, *Bounded gaps between primes in short intervals*, Theorem 1.1 and Corollary 1.2, using a fixed exponent such as \(3/4\). Equivalently tile the central part of the interval by \(\gg Q^{1/4}/\log Q\) disjoint subintervals of length comparable to \(Q^{3/4}\), each containing a stated short window and \(\gg Q^{3/4}/(\log Q)^k\) bounded-gap pairs. This avoids outer endpoint effects. Select a subset of the \(p\)'s separated by a sufficiently large fixed integer \(L\), losing at most a constant factor by greedy thinning. Fix one witnessing predecessor \(q\) for each retained \(p\). For sufficiently large seed every selected prime and its predecessor exceed \(P^+(m)\).

Write \(Q'=\varphi(mp)\log(mp)\). Uniformly at large parents with \(r_m\ge a\),
\[
            \frac{Q'}{p^2}
       =\frac{Q}{p}\left(1-\frac1p\right)
                     \left(1+\frac{\log p}{\log m}\right)\to2. \tag{7}
\]
Indeed \(p\sim Q\) and \(am\log m\le Q\le m\log m\). The ensuing reciprocal jumps from a given parent therefore total \(O(1/Q)\), with the first asymptotic to \(1/Q\) and all subsequent \(O(1/Q^2)\). Inductively the ratios remain above \(a\) and in the prescribed interval: until a first exit, (7) ensures at least quadratic growth up to a fixed factor, and \(O(1/Q_b)\) is less than the seed's margin. Infinite descendants exist by (6) and the path ratios decrease to \(x>0\). The limits form a compact set by finite branching and uniform tail bounds.

At level \(m=vp\) write \(z=r_m,\ z'=r_{vq}\), and \(Q_m=\varphi(m)\log m\). The following move from \(m\) is asymptotic to \(Q_m\), so \((z-x)Q_m\to x\). The exact displacement is
\[
                z-z'=r_v(p-q)/(pq).
\]
By (7), \((z'-x)Q_m=x(1-2(p-q))+o(1)\). The bounded even difference takes one value \(g_0\) on an infinite subsequence. Both ordinary patterns through \(Q_m\) prescribing the supports \(m\) and \(vq\) exist and are disjoint. They have weights \(V(Q_m)/\varphi(m)\), \(V(Q_m)/\varphi(vq)\). Since \(\log Q_m\sim\log m\) and \(\varphi(vq)/\varphi(m)=(q-1)/(p-1)\to1\), both physical masses at \(h_i=1/Q_m\) tend to \(e^{-\gamma}\). The remaining independent tail has rescaled expected loss \(O(1/\log Q_m)\), proving weak convergence in (4), including tightness. A finite one-sided derivative would force vague convergence on its open half-line to constant Lebesgue density, which cannot dominate the positive atom there. Alternatively shrink a fixed test interval around the displayed atom after taking the subsequence. These two prefix families have positive finite rescaled gap constants on their respective sides. If \(x=A/B\) were rational, each distinct \(r_m\) would satisfy \(|r_m-x|\ge1/(Bm)\). Already the upper anchors violate this for large \(m\).

## Frostman estimate and other denominators

Different children have anchor separation \(\ge a|p-p'|/(4Q^2)\). Descendants of either child are within \(C_0/Q^2\) of its anchor by (7). Take \(L>16 C_0/a+4\) in the thinning step. The convex hulls of sibling branches are separated by \(c/Q^2\) for some fixed \(c>0\). An interval of length \(r\) meets at most \(O(1+rQ^2)\) children of a parent.

Share mass equally among all its retained children. For a branch ending at \(m=b\prod_{i\le j}p_i\), the product of the reciprocal branching counts is at most
\[
 m^{-1}\exp\{C_1(\log\log m)^2\}.
\]
Indeed each factor is at most \(C(\log p_i)^A/p_i\), with a harmless seed factor, and \(j=O(\log\log m)\) by (7). Hence the parent occupies at most \(Q^{-1}\exp[C_2(\log\log Q)^2]\), each child at most \(Q^{-2}\exp[C_2(\log\log Q)^2]\). A single path has zero mass. For an interval of positive mass, pass to the first parent where its support intersections use two or more children. All its mass lies in that parent, and \(r\ge c/Q^2\). For \(r\le1/Q\), multiply the child estimate by \(O(1+rQ^2)\) to obtain (3). For \(r\ge1/Q\), use the parent estimate and eventual monotonicity of \(u\exp[C_2(\log\log(1/u))^2]\) near 0. Constants absorb the initial finite depths. The mass distribution principle now gives dimension one.

For \(n\) between \(2^k\) and \(2^{k+1}\), cover all centres violating (5) at this \(n\) by one interval about \(r_n\) of length at most \(O(2^{-k}\exp[-C'(\log k+O(1))^2])\). Apply (3) and sum over \(O(2^k)\) integers; the resulting total \(\ll\exp[-c(\log k)^2]\) is summable if \(C'\) is sufficiently large. Borel–Cantelli proves (5). The critical anchors on each side give exponent at least one and (5) gives the reverse bound.

## Scope and source priority

The one-sided cylinder, power-exponent/dimension argument of euler-approximation-local-holder.md and the affine-error arguments in W28's Peano and slope-spectrum work precede this note. The earlier common-radius-sharp-spectrum.md (blob 043b4e36512311757918d128ebfd38d76dc16101 in the priority snapshot), localized-falconer-large-intersection-and-common-prime-octaves.md (318463ded324b231768caed980190284cba5edfb), and atomic-tangents-and-punctured-profiles.md construct other slope or tangent conditions. Here the scale is the physical reciprocal cylinder mass, both signed atomic submeasures have the explicit finite weight at the same radii, and the construction attains the critical logarithmic height without an appeal to an unbounded cylinder density. Equation (1) is a necessary condition. Neither its converse nor exclusion at any particular nonattained rational follows. The registered derivative problem remains open.

Prime source: R. Alweiss and S. Luo, *Bounded gaps between primes in short intervals*, Research in Number Theory 4 (2018), DOI 10.1007/s40993-018-0109-y; arXiv:1707.05437.
