# Tests for a projective realization at the extremal second moment

The [sharp abstract profile](EXTREMAL-PACKING.md) at \(Q=432\) consists of a single weight-12 pivot \(p\) and 32 weight-three short directions \(C\). This section requires a projective realization satisfying all vector-host cover axioms. The 72 hosts avoiding \(p\) meet \(C\) in quadrangles and give each point of \(C\) degree nine. Let \(U\) be the number of coplanar four-sets of the form \(p\) plus three points of \(C\), and \(V\) the number of coplanar four-subsets of \(C\).

## The residual ternary code and the pivot secants

In a projective hyperplane \(E\), write \(a=|C\cap E|\), \(b=\mathbf 1_{p\in E}\). Its total short weight is \(3a+12b\); the hyperplane host identity gives \(a+4b-8\) contained hosts. Let \(j\) of them avoid \(p\). A contained residual host contributes four \(C\)-incidences, while a crossing one contributes at most two, since its intersection with \(E\) is a projective line and \(C\) is a cap. Thus \(9a\le144+2j\le144+2(a+4b-8)\). Positivity of the contained-host count and this inequality give
\[
 b=0:\quad8\le a\le18,\qquad b=1:\quad4\le a\le19.
\]
The 32 columns representing \(C\) span the full seven-space, since they have total weight 96 exceeding the hyperplane maximum 75. They therefore define a projective ternary \([32,7]\) code with minimum distance at least 13. Words arising from forms nonzero on the pivot have weights from 14 through 24; the rank-six subcode annihilating the pivot has weights from 13 through 28. There are at least 144 dual words of weight four, one opposite pair for each of the 72 residual quadrangles.

Let \(t_i\) be the number of the 37 pivot hosts containing \(i\) points of \(C\), \(0\le i\le3\). The hosted pairs within \(C\) consist of 432 in the 72 residual blocks and \(t_2+3t_3\) in the pivot blocks, leaving \(64-t_2-3t_3\) missing. In a coplanar nonhost quadrangle \(p,A,B,D\) all three pairs among \(A,B,D\) must be missing. For example, the line \(AB\) meets \(pD\) in a nonshort point. The pair \(pD\) has a host because the pivot is maximal. If \(AB\) also had one, uniqueness at this nonshort point would put both lines in the same host. Each missing pair gives at most one such quadrangle containing \(p\), since three noncollinear points determine a plane, and a ternary projective plane contains at most four cap points. This is the [opposite-secant argument](../support31/OPPOSITE-SECANT-BOUND.md) specialized to a maximal pivot. Hence
\[
 3(U-t_3)\le64-t_2-3t_3,\qquad U\le21.
\]

## The upper fourth-moment bounds

For \(b=0,1\) let \(m_i^{(b)}\) sum \(\binom ai\) over hyperplanes with that pivot status. Every two or three distinct points of the cap are independent. In rank seven there are 364, 121, 40 and 13 hyperplanes through any independent subset of sizes one through four. A triple of \(C\) lying in a plane with the pivot belongs with the pivot to 40 hyperplanes instead of 13. This gives
\[
\begin{array}{c|rrrr}
 b&m_0&m_1&m_2&m_3\\\hline
 0&729&7776&40176&133920-27U\\
 1&364&3872&19840&64480+27U.
\end{array}
\]
Across both statuses, \(m_4=13\binom{32}{4}+27V\).

For an integer \(a\) in the interval \([l,h]\), the product \((a-l)(a-j)(a-j-1)(a-h)\) is nonpositive. Subtracting it from \(24\binom a4\) gives a cubic polynomial majorizing \(24\binom a4\). For \(b=0\) use the roots \(8,13,14,18\), whose coefficients in the basis \(\binom a0,\ldots,\binom a3\) are \((-26208,7644,-1752,282)\). For \(b=1\), using \(4,11,12,19\) gives \((-10032,4092,-1212,240)\), and \(4,10,11,19\) gives \((-8360,3500,-1088,228)\). Substitution into the moment table yields
\[
 108V+189U\le18896,\qquad 108V+243U\le19360 .
\]
In particular \(72\le V\le174\); if \(U=21\), then \(V\le132\). Exactly \(2V\) dual words have weight four because every triple of columns is independent and a coplanar quadruple gives one relation up to sign. These are necessary tests on the 32 positive nonpivot columns, not an existence proof for an extremal completion.
