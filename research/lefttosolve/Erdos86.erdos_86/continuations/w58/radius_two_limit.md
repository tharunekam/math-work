# The asymptotic radius-two degree problem has a limit

Let \(a_n\) be the largest possible minimum vertex degree in the geometric closed radius-two ball about 0 in a square-free spanning subgraph of \(Q_n\). Degrees count all retained incident edges, including those leading outside the ball. The unconditional \(2/3-10^{-5}\) upper bound in `radius_two_gap.md` applies to \(a_n/n\) for \(n\ge100000\). Here we give an exact finite reconstruction, a limit, and two certified approximation bounds. None is an upper bound on the unrestricted edge density of an arbitrary cube.

## All feasible choices at the third layer

Set every edge above weight three to zero. This changes no degree in the ball. The root has retained set \(R\subseteq[n]\); at each singleton use an arc \(i\to j\) to record its edge to the pair \(ij\). An opposite pair of arcs on two labels in \(R\) is forbidden. This is precisely the constraint from squares based at 0.

For each triple \(ijk\), form a conflict graph on its three pair sites \(ij,ik,jk\). Join \(ij,ik\) when \(i\to j,i\to k\), and use the two cyclic versions. The top edges from these three sites to \(ijk\) may occupy **any independent set** of that graph, with no coupling between different triples. Indeed, each possibly full square not based at 0 is based at one of the three singletons and has exactly the two tested top edges. Conversely every root, singleton and pair degree in a choice of arc data and independent sets is its ordinary edge count. This parametrizes every achievable radius-two degree profile, without prescribing degrees at triples.

There is a finite linear program for fixed \(R\) and arcs. At each triple choose a probability distribution on its at most eight independent sets. For every pair \(ij\), its expected degree is its zero, one or two singleton edges plus the sum of the probabilities that \(ij\) is selected at its triples. Maximize a common lower bound \(t\) for these expectations and for the already fixed root and singleton degrees. Integer vertex choices give exactly the graph problem. Given an optimum of the fractional program, sample the independent sets at distinct triples independently. The degree of a fixed pair, apart from its bottom edges, is a sum of \(n-2\) independent Boolean variables. The union bound yields a simultaneous loss at most
$$
\sqrt{(n-2)\log(2\binom n2)/2}
$$
for \(n\ge3\), with positive probability. Thus maximizing this finite program over the allowed root/arc data changes \(a_n/n\) by at most \(O(\sqrt{\log n/n})\). The root/arc optimization remains combinatorial.

## Blowing up the labels

For every \(n\ge1\) and \(N\ge2n\),
$$
a_N \ \ge\ \lfloor N/n\rfloor(a_n-2)+2.
$$
Let \(b=\lfloor N/n\rfloor\), and partition the new labels into \(n\) groups of sizes \(b\) or \(b+1\). Copy root edges by group. Copy singleton arcs between distinct groups and omit all arcs within a group. For a triple meeting three distinct groups, copy exactly the old top choices. For a triple meeting two groups, retain the top edge from its same-group pair, and no other top edge. For a triple in just one group, retain all three top edges. These last choices are independent in their conflict graph: an arc between two labels of the same group is never present.

The new root degree is at least \(b a_n\). For a singleton, the only old incident edge that fails to have at least \(b\) copies is its possible edge to the root, which is counted once. Its degree is at least \(b a_n-(b-1)\). For a pair in distinct groups, only the at most two bottom edges are counted once instead of \(b\) times; its degree is at least \(b a_n-2(b-1)\). A pair within one group has all \(N-2\) top edges and this is at least \(b(a_n-2)+2\), because \(b\ge2\) and \(a_n\le n\). This proves the construction. In particular, taking the lower limit over \(N\) for each \(n\), then a subsequence of \(n\) maximizing the upper limit, proves existence of
$$
\rho_2=\lim_{n\to\infty} a_n/n,\qquad (a_n-2)/n\le\rho_2 .
$$

## Random restrictions in the other direction

For \(m\ge3\) let \(K=1+m+\binom m2\). Then
$$
\rho_2\le \frac{a_m+2}{m}+\sqrt{\frac{\log(2K)}{2m}}.
$$
For an \(N\)-cube realizing \(a_N\), choose \(m\) distinct axes uniformly and in order, and take their face through 0. Consider any one of its \(K\) ball positions and condition on the actual labels of the \(j\le2\) axes in that position. Its ambient degree is at least \(a_N\). Of its retained axes, write \(u\) for the number among the \(j\) anchors. The expected restricted degree is
$$
u+(m-j)(d-u)/(N-j)\ \ge\ m d/N-j,\qquad d\ge a_N .
$$
For \(N>m\) the other axes are a uniform sample without replacement. The probability of a drop by \(t\) below this conditional mean is at most \(\exp(-2t^2/(m-j))\). For completeness, expose the sampled binary entries successively and take the conditional expectation of their final sum. At each exposure the two possible next conditional expectations differ by at most one: the direct unit difference is reduced by the change in the number of remaining successes. For a centered variable in an interval of length one the log moment generating function has value and derivative zero at 0 and second derivative at most \(1/4\) (the variance under exponential tilting). Iterating conditional expectations and minimizing the exponential bound proves the stated tail inequality. This argument also proves the independent-bit bound in the program above.

Take \(t=\sqrt{m\log(2K)/2}\). With probability at least one half all \(K\) restricted degrees are at least \(ma_N/N-2-t\). The face is square-free, so \(a_m\) is at least this number. Pass to \(N\to\infty\). Together the two inequalities give a finite, explicit two-sided approximation to the same limiting constant. They do not determine its exact value.
