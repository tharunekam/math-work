# Simultaneous local dimensions and infinite derivative of the totient distribution

Let \(\mu\) be the limiting law of \(\varphi(n)/n\), and \(F\) its continuous distribution function. Write \(M_+(x,h)=\mu((x,x+h])\) and \(M_-(x,h)=\mu([x-h,x))\). Define \(\underline d_\pm,\overline d_\pm\) by the lower and upper limits of \(\log M_\pm(x,h)/\log h\).

**Theorem.** Fix \(0\le s\le1\) and \((1+s)/2\le t\le1\). In every nonempty open interval \(U\subset(0,1)\), the set of points satisfying
\[
 \underline d_-=\underline d_+=s,\qquad
 \overline d_-=\overline d_+=t,\qquad
 \lim_{h\downarrow0}\frac{M_\pm(x,h)}h=+\infty
\]
has Hausdorff dimension exactly \(s\) and packing dimension exactly \(t\). It contains a set of full measure for a nonatomic Cantor probability. In particular, there is a locally full-dimensional set with both genuine one-sided local dimensions equal to 1 and ordinary extended derivative \(F'=+\infty\). This result concerns the infinite derivative, leaving the finite positive derivative question open.

## Branches and scales

Use the classical random product \(X=\prod_p(1-1/p)^{B_p}\) for \(\mu\), where the independent Bernoulli bits have probabilities \(1/p\). Choose a finite squarefree seed \(m_0\) with \(\varphi(m_0)/m_0\) in \(U\). Such products are dense: the positive logarithmic jumps \(-\log(1-1/p)\) tend to zero with divergent sum, so a sufficiently late partial sum approximates any given positive target from either endpoint of a crossing jump. Start the subsequent scales sufficiently late to keep every point constructed in \(U\) and bounded below by a fixed \(c>0\).

Set \(L_j=\log P_j,\ S_j=\sum_{i=1}^jL_i\), and \(A_j=S_j/L_j\). We choose scales so that
\[
 \liminf S_j/L_{j+1}=s,\quad \limsup A_j=2t,\quad
 L_{j+1}\ge2L_j+\sqrt{L_j},\quad L_{j+1}\ll_{s,t} L_j^2. \tag{1}
\]
For \(2t>1\), put \(B=2t,\ R=B/(B-1)\ge2\). At ordinary steps take \(L_{j+1}=R L_j+\sqrt{L_j}\). At indices \(j=2^k\) take the larger of the ordinary value and \(S_j/s\) if \(s>0\), or \(L_j^2\) if \(s=0\). All \(A_j\le B\) by induction. Along the ends of the unbounded ordinary runs \(A_j\to B\), since the ordinary recurrence is \(A_{j+1}=1+A_j/R+o(1)\), a contraction. When \(s>0\), if \(a=\liminf A_j\), the two update rules imply \(a\ge1+\min(a/R,s)\). Hence \(a\ge1+s\), since \(B\ge1+s\), and the special steps give \(a\le1+s\). For \(s=0\), the special steps force \(A_{j+1}\to1\). Now \(S_j/L_{j+1}=A_{j+1}-1\). The case \(2t=1\) forces \(s=0\); use \(L_{j+1}=L_j^2\) throughout. This proves (1).

The surplus \(\Delta_j=2L_j-S_j>0\) satisfies \(\Delta_{j+1}\ge\Delta_j+\sqrt{L_j}\). In fact \(\Delta_j\gg \sqrt{L_j}\): if \(L_j\le4L_{j-1}\) use the last increment; otherwise \(S_{j-1}\le2L_{j-1}<L_j/2\), and \(\Delta_j=L_j-S_{j-1}>L_j/2\).

At each level \(j\), choose a prime \(p_j\in[P_j,2P_j]\) among the following regular choices. With \(P=P_j,L=\log P\), consider all dyadic lengths \(D\) between \(\exp(2L^{1/3})\) and \(P\). Partition the band into half-open cells of length \(D\), possibly clipping the last one. Remove from the choices the first and last \(\lceil D\exp(-L^{1/3})\rceil\) primes in each cell, at each scale. The number removed is \(O(LP\exp(-L^{1/3}))=o(P/\log P)\). Consequently there are \(\asymp P/\log P\) choices by the prime number theorem. Each retained prime has, on each side within distance \(D\), at least \(\lfloor D\exp(-L^{1/3})\rfloor\) primes of the original band. The neighbors may be used as arithmetic anchors regardless of their eligibility for further branching.

Let \(x\) be the infinite product with the seed and these choices. Write \(m_j=m_0\prod_{i\le j}p_i\) and \(r_j=\varphi(m_j)/m_j\). Uniformly on all paths, \(\log m_j=S_j+O(j+1)\) and
\[
 c'P_{j+1}^{-1}\le r_j-x\le 2r_j/P_{j+1}
\]
for a constant \(c'>0\): the first omitted prime lies in \([P_{j+1},2P_{j+1}]\) and the sum of all later reciprocals is \(o(P_{j+1}^{-1})\).

## Two-sided mass at every radius

Take a fixed \(K=32\). For \(K/P_{j+1}\le h\le K/P_j\) put \(Z=P_{j+1}^2\). Any pattern with exactly the primes of squarefree \(m\) selected through \(Z\) has probability
\[
 \prod_{p\le Z}(1-1/p)\prod_{p\mid m}(p-1)^{-1}\gg (m\log Z)^{-1}
\]
when its prime factors are all at most \(Z\). The independent tail moves the resulting anchor down by at most \(\varepsilon/P_{j+1}\) with probability \(1-o(1)\) for any fixed \(\varepsilon>0\): its expected logarithmic decrement is \(O(1/Z)\) by summing \(O(n^{-2})\). Choose \(\varepsilon\) smaller than \(c'/4\).

The pattern \(m_j\) supplies mass in the right half-window. For the left half-window use all disjoint patterns \(m_jq\) with \(P_{j+1}/8\le q\le P_{j+1}/4\). The additional decrement is between \(4r_j/P_{j+1}\) and \(8r_j/P_{j+1}\), placing each tail-controlled pattern strictly between \(x-h\) and \(x\). Their summed additional odds are \(\gg1/\log P_{j+1}\) by the PNT. Both sides therefore carry at least \(\gg1/(m_j(\log Z)^2)\).

There are more anchors once \(hP_j^2\) is large. Replace \(p_j\) by original-band primes \(q\) on each respective side with \(0<|q-p_j|\le hP_j^2/128\). Their anchor differences from \(r_j\) are \(r_{j-1}|q-p_j|/(p_j q)\), between \(c|q-p_j|/(4P_j^2)\) and \(h/128\). The displacement of \(x\) and the controlled tail are \(O(P_{j+1}^{-1})=o(P_j^{-2})\), so these disjoint patterns land on their indicated side within \(h\). Their denominators are at most \(2m_j\). The available radius in the prime variable is at most \(P_j/4\). When it is at least \(2\exp(2L_j^{1/3})\), a dyadic \(D\) between half its value and the full value gives \(\gg hP_j^2\exp(-L_j^{1/3})\) neighbors on each side. For smaller values the baseline patterns suffice. Combining the estimates, with constants uniform over branches and radii, gives
\[
 \log M_\pm(x,h)\ge
 -S_j+\log\max(1,hP_j^2)-E_j,\qquad
 E_j=O(L_j^{1/3}+j+\log L_{j+1})=o(\sqrt{L_j}). \tag{2}
\]
Here \(j=O(\log L_j)\) by (1). With \(H=\log(1/h)\), (2) gives \(\log(M_\pm/h)\ge\Delta_j-E_j\to\infty\) on the entire construction. It also gives \(\underline d_\pm\le s\) by taking \(h=K/P_{j+1}\). At all radii the exponent is bounded above by
\[
 \frac{S_j-\max(0,2L_j-H)}{H}+o(1)
 \le \frac{S_j}{2L_j}+o(1),
\]
since \(S_j<2L_j\) and \(H\ge L_j-O(1)\). Thus \(\overline d_\pm\le t\).

## Exact dimensions

Give the surviving choices equal independent weights and call the image probability \(\nu\). Let \(N_j\) be the number of length-\(j\) words. Then \(\log N_j=S_j+O(j\log L_j)=S_j+o(L_j)\). Two distinct level-\(j\) cells first splitting at \(i\le j\) have distance \(\gg P_i^{-2}\ge c''P_j^{-2}\), by the anchor spacing and the \(O(P_{i+1}^{-1})\) descendant tails. Make \(P_1\) large for uniform separation. For \(K/P_{j+1}\le h\le K/P_j\) an interval of radius \(h\) meets at most a constant number of level-\((j-1)\) cells, because \(P_j/P_{j-1}^2\to\infty\), and within each it meets \(O(1+hP_j^2)\) level-\(j\) cells. Therefore
\[
 \nu(B(z,h))\ll (1+hP_j^2)/N_j. \tag{3}
\]

For \(0<d<s\), (3) is \(O_d(h^d)\). When \(h\le P_j^{-2}\) this follows from \(S_j/L_{j+1}\ge s-o(1)\); when \(h\ge P_j^{-2}\), use \(S_j/L_j\ge1+s-o(1)\) and \(h\le K/P_j\). Every set of positive \(\nu\)-measure thus has Hausdorff dimension at least \(s\). This bound is automatic for \(s=0\). At the scales \(h=P_j^{-2}\) along which \(A_j\to2t\), each ball has \(\nu\)-mass at most \(h^{t-o(1)}\). Every set of positive \(\nu\)-outer measure therefore has upper box dimension at least \(t\). By the countable-cover characterization of packing dimension, every positive-\(\nu\) set has packing dimension at least \(t\).

For completeness, for any finite measure on the line, the set with lower symmetric local dimension \(<a\) has Hausdorff dimension \(\le a\). Use the arbitrarily small balls of mass \(\ge h^a\), a disjoint selection with fivefold dilates covering the set, and the finite total mass. The set with upper symmetric local dimension \(<a\) is a countable union of bounded sets of upper box dimension \(\le a\): on each piece all balls at its points have mass at least \(h^a\) for all sufficiently small \(h\), so a maximal separated family has cardinality \(O(h^{-a})\). In both statements use rational intermediate thresholds to handle nonstrict level bounds. Applied to \(\mu\) and the preceding estimates for \(\nu\), these facts give symmetric lower local dimension \(\ge s\) and upper local dimension \(\ge t\) for \(\nu\)-almost every \(x\). Symmetric masses dominate each one-sided mass, so each one-sided exponent is at least the matching symmetric exponent. Combined with (2) this proves the four simultaneous equalities. Conversely the specified level set has symmetric lower exponent \(\le s\) and symmetric upper exponent \(\le t\), giving the claimed global Hausdorff and packing upper bounds. The constructed \(\nu\) has no atoms even when \(s=0\).

**Context.** G. Tenenbaum and V. Toulmonde, *Sur le comportement local de la répartition de l'indicatrice d'Euler*, Functiones et Approximatio 35 (2006), 321–338, [DOI](https://doi.org/10.7169/facm/1229442631), study local concentration and the expansion at the endpoint. V. S. Sehrawat, *Arithmetic limiting laws over shifted primes: Hausdorff dimension zero, Fourier decay, and absolute continuity*, [arXiv:2603.11196v18](https://arxiv.org/abs/2603.11196v18), studies, among other quantities, dimensions of full-measure carriers and information dimensions of arithmetic laws. The construction above uses just the random product, the PNT, Mertens' theorem and elementary covering arguments.
