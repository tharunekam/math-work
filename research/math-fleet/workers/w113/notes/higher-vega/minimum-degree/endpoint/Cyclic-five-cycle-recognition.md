# A uniform gap for positive cyclic columns and recovery of the five-cycle

Let \(G\) be a finite graph that admits a homomorphism to some cyclic graph on \(6k\) sites with differences \(\pm k,\ldots,\pm(2k-1)\). Give its vertices positive probability weights and suppose every weighted degree is at least \(1/3\). Let \(\beta\) be the least unordered edge mass of a physical half, allowing a fraction of each vertex. If
\[
          \beta(G)\ge 1/50-\varepsilon,\qquad 0\le\varepsilon\le 1/800000 ,
\]
then **\(G\) has a homomorphism to the five-cycle. In every cyclic representation of \(G\), every column omits at least one of its six sites.** For ordinary finite graphs, the same conclusion follows from the corresponding lower bound on every \(\lfloor n/2\rfloor\)-vertex set. At equality these are exactly the balanced complete five-cycle blow-ups with even part sizes. Each of those blow-ups admits a cyclic representation, by splitting the five-cycle's angular order into partial columns (an explicit representation is given below).

## The mass of all full columns

Fix a cyclic representation and write \(H\) for its completion after topologically ordering the partial columns as in [the all-cyclic theorem](All-cyclic-images-at-one-third.md). The ordering leaves all joins to full columns intact. Completing edges can only increase \(\beta\). Write \(\rho,\alpha\) for the ordered density and independence ratio of \(H\). The [Razborov bound and its inversion](../Andrasfai-edit-robustness.md) give \(\alpha\le2/5+7\varepsilon\), so this bounds each degree. Every physical vertex in a full cyclic column has degree exactly \(1/3\) even after completion. It follows already that all edges allowed at that vertex must be present in \(G\).

A full column of mass \(p\ge1/2\) would give \(\beta(H)\le399/20000\) by the [heavy-shell theorem](Arbitrary-heavy-six-cycle.md). Assume all full columns weigh less than \(1/2\). Apply the [physical midpoint bound](All-cyclic-images-at-one-third.md) and use its notation. If there is an ambiguous terminal full column, let \(x\ge y\ge z\) be its phase masses and \(u=x+y\).

* For \(u\ge1/3\) and \(x+z<1/3\), the independent base gives \(x-z\le2(\alpha-1/3)\), so \(x<7/30+7\varepsilon\). The selected half has cost at most \(x/12<1/50-\varepsilon\). For \(x+z\ge1/3\) the other choice gives cost at most \((7/12)^2/24\).
* For \(49/200\le u\le1/3\) the exterior-base mixture from the all-cyclic theorem now costs at most \(H(u)+7\varepsilon\), where \(H(u)\) denotes the rational bound there. Indeed \(\rho\le R_u+7\varepsilon\), \(R_u=2/5-u/15\), and the change in the bound is at most \(7\varepsilon(\lambda(1-\lambda)o+\lambda^2/2)\le7\varepsilon\). Its original gap from \(1/50\) is at least \((56371/400000)/(5400(4/3)^2)>1/70000\). This exceeds \(8\varepsilon\).
* For \(0\le u\le49/200\), the interval cap at density \(\rho\) equals \((\rho^2+(u-\rho+1/3)_+^2/3)/8\). As a function of density between \(1/3\) and \(1/2\), its derivative lies between zero and \(1/8\). Here \(u\le49/200\) and \(R_u+7\varepsilon<1/2\). Thus the cap increases by less than \(\varepsilon\) over the value \(I(u)\) at \(R_u\). Convexity and the two exact endpoint values give \(I(u)\le1/50-u/12000\), since the magnitude of the secant slope is \((4541/216000000)(200/49)>1/12000\). The lower bound on \(\beta\) forces \(u\le24000\varepsilon\). Even the relaxed upper bound \((\rho^2+u^2/3)/8\) now gives \(\rho>39/100\), as is seen by substituting the allowed maximum of \(u\). Consequently \(D=\rho-1/3>u\), and the midpoint correction \((u-D)_+^2/3\) vanishes.

Without an ambiguous full column the uncorrected density bound holds at once. We have therefore proved
\[
       \rho\ge\sqrt{4/25-8\varepsilon}\ge2/5-11\varepsilon .
\]
If \(P\) is the total weight of all full columns, their rows of degree exactly \(1/3\) give
\[
       \rho\le (1-P)(2/5+7\varepsilon)+P/3
             \le 2/5+7\varepsilon-P/15,\qquad P\le270\varepsilon .
\]

## Recovering the homomorphism on the original graph

In each full column delete the edges between the cheapest adjacent pair of its six sites. Their mass is \(\min(xy,xz,yz)/4\le p^2/36\) by the geometric mean bound on the three products. The remaining directed cycle edges form a path, so the topological ordering of partial columns produces a word of singleton phases. Its forward-successor graph maps into an Andrásfai graph by the [explicit angular embedding](Mixed-support-circular-windows.md). Apply the same deletions to \(G\). Their total unordered mass \(\xi\) satisfies
\[
       \xi\le\sum_r p_r^2/36\le P^2/36\le2025\varepsilon^2,\qquad
       \varepsilon+\xi < 1/600000 .
\]
The [improved edit-recognition theorem](../Improved-Andrasfai-recognition.md), applied to the original graph at minimum degree \(1/3\), now recovers a five-cycle map on all its physical vertices.

To exclude a full column even in a representation of a possibly incomplete \(G\), take six physical representatives, one from each of its six sites. All their host edges are present by tightness. Each outside vertex in phase \(O_i\) sees both sites of the opposite pair of phase \(i\). Its class has total mass \(1/3-(p-m_i)/2>1/12\), where \(m_i\) is the phase mass. Thus each of the three opposite pairs has a physical common neighbour. Under any map of the six-cycle into the five-cycle, consecutive steps lift to signs \(\pm1\). Six steps summing to zero modulo five have exactly three of each sign. If opposite vertices have a common neighbour, the three-step sum between them cannot be \(\pm1\), since adjacent vertices in the five-cycle have no common neighbour. The first three steps must therefore have the same sign, and the remaining three have the opposite sign. At most one of the three opposite pairs can satisfy this condition. This contradicts the actual common neighbours.

The [five-class and ten-half estimates](../Five-cycle-stability.md) apply to \(G\) in the recovered partition. With \(\eta=\sqrt{9/400+2\varepsilon}-3/20\le20\varepsilon/3\), every part weight belongs to \([1/5-2\eta,1/5+3\eta]\), and the total missing allowed edge mass is at most \(5\varepsilon(1/5+3\eta)/(1/10-6\eta)\). For unweighted graphs the two-coordinate rounding and equality calculation there give the stated parity requirement. To exhibit an equality representation, use residues \(0,6,12,18,24\) modulo \(30\) in walk order: all five forward differences are six, which belongs to \([5,9]\).

The more general [theta classification](Cyclic-five-cycle-theta.md) determines exactly which cyclic graphs with a full column can admit any five-cycle map, at arbitrary half density.
