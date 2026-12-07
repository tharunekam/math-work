# Uniformly sparse halves in regular saturated cyclic graphs

Let \(G\) be a finite maximal triangle-free graph with a homomorphism to some cyclic host \(C_k\) and with every vertex of degree \(n/3\). Its occupied image can be a proper subset of the host. Then
\[
                 \min_{|S|=\lfloor n/2\rfloor}e(S)
                    \le \frac{399}{20000}n^2<\frac{n^2}{50}.
\]
This includes all orders and all cyclic indices. The same statement holds for arbitrary real weights of weighted degree exactly \(1/3\) on every occupied site of an ordered graph consisting of full six-cycles and singleton columns. Edges between columns go from an earlier phase \(i\) to a later phase \(i+1\bmod3\). Such an ordered graph can have any sequence of phases. In particular, saturation is only needed to pass from arbitrary occupied masks to this exact representation. Every spanning subgraph of one of the resulting regular weighted blow-ups inherits its upper bound.

The [saturation characterization](One-full-column-and-saturation.md) proves that each partial column of a saturated support splits into a word of singleton sites without changing any adjacency. Its local argument about a missing intervening neighbour applies also if there is no full column. There is no need to merge consecutive equal letters. Splitting a column increases the index of the representing cyclic graph if necessary. In this representation one may move a cut past any number of initial columns by translating around the larger cyclic host, which shifts by one the phases of the columns carried across the cut.

## A cut at which the three colour classes have equal mass

Normalize the total capacity to one and choose an arbitrary initial cut. Write \(V_i\) for the three phase totals and \(L_i\) for the cumulative mass of phase \(i\) before the current column. Define
\[
                   d_i=V_i-L_i+L_{i+1}-1/3.
\]
The sum of the three \(d_i\) is zero. A singleton of phase \(j\) has degree \(L_{j-1}+V_{j+1}-L_{j+1}\). Regularity therefore says \(d_{j+1}=0\). Processing its mass \(w\) adds \(w(e_{j-1}-e_j)\) to \(d\), so its two boundary vectors belong to the line spanned by \(e_{j-1}-e_j\).

At a full column opposite capacities agree, by subtracting opposite degree rows. Write \(m_i\) for its phase masses. The common degree equation for a site of phase \(i-1\) is
\[
          \frac13=V_i-L_i+L_{i+1}+\frac{m_{i+1}-m_i}{2}.
\]
Thus the deviation before the column is \(d_i=(m_i-m_{i+1})/2\), and processing the column negates \(d\). If no column boundary had \(d=0\), a singleton would preserve the unoriented line of the nonzero deviation and a full column would preserve that same line by negation. This is also true if only full columns occur. After a full circuit \(d_i^{\rm end}=V_{i+1}-1/3=d_{i+1}^{\rm start}\). Cyclic permutation by one has no invariant real line on the plane with coordinate sum zero: a real eigenvalue must be one since its cube is one, and equal coordinates sum to zero only for the zero vector. This contradicts an everywhere nonzero deviation. At a boundary where the deviation vanishes, the three colour masses after moving the cut are \(V_i-L_i+L_{i+1}=1/3\): the moved prefix changes its old phase \(i+1\) to the new phase \(i\). Use this cut henceforth.

For this cut, the three quantities \(L_i+m_i/2\) at a full column have a common value, its centre \(t\). The three cumulative masses immediately after a full column are the reflections of those before it in this same number. At a singleton \(j\) the other two cumulative masses are equal. Starting at \(L=(0,0,0)\), at every column boundary at least two of the cumulative masses agree: a full reflects their equality, while a singleton changes only the coordinate whose other two are equal. In particular every full column has at least two equal phase masses.

## An exact prefix identity

For each phase \(j\), select all of phase \(j-1\) and the earliest \(x\) of phase \(j\). At \(x=1/6\) the resulting selection is a true half. Its edge cost is the integral of the degree into phase \(j-1\) over the selected prefix of \(j\). A singleton \(j\) sees \(L_{j-1}\) of that phase, which equals the other unchanged cumulative mass. A full-column site of phase \(j\) sees \(L_{j-1}+m_{j-1}/2=t\). These contributions use the actual six-cycle matching, including when capacities of two different phases differ.

For boundary triples \(L\), define \(P_j(L)=-(L_j-L_{j-1})^2/2\) if the other two coordinates agree, and zero otherwise. Let \(E_j\) be the cost accumulated through the current boundary. Then the exact identity is
\[
                      E_j=\frac{L_j^2}{2}+P_j(L).
\]
It holds initially. During a singleton \(j\), write \(t\) for the common unchanged cumulative mass. The change of \(L_j^2/2-(L_j-t)^2/2\) is exactly \(t\) times the selected mass. This works for an interior cut of the singleton too. A singleton of another phase contributes zero, while \(L_j\) and \(P_j\) remain unchanged: the two coordinates distinct from the changing phase agree at both boundaries, and if all three temporarily agree then the potential is also zero. A completed full column leaves every \(P_j\) unchanged, since simultaneous reflection in \(t\) preserves equalities and squared differences. Its cost increment is \(tm_j=((L_j+m_j)^2-L_j^2)/2\). This proves the identity by induction.

If the selected prefix stops a distance \(y\) into a full phase of mass \(m_j\), its excess above \(x^2/2\) is exactly \(P_j(L)+y(m_j-y)/2\), with \(L\) taken before this column. In particular a prefix ending at a boundary or in a singleton costs at most \(x^2/2\). Inside a full phase it costs at most \(x^2/2+m_j^2/8\).

## Only two full columns can cause a loss

Set \(x=1/6\). If some phase prefix reaches its target outside the interior of a full phase, use it. Otherwise the three phases can meet their targets in at most two different full columns. The centres strictly increase, because the cumulative coordinates are nondecreasing and all full phases have positive mass. A full column has its centre strictly inside all three of its cumulative phase intervals. If its centre is below \(x\) and one phase crosses \(x\) there, every later full centre exceeds \(x\). The analogous argument applies to a centre above \(x\); a centre exactly \(x\) contains all three crossings. Thus at most the last full centre below and the first full centre above can matter.

When there is just one crossing column of total mass \(p\), some phase has mass at most \(p/3\), so the minimum half costs at most \(1/72+p^2/72\). If there are two crossing columns, one of them contains exactly one of the three crossings. In that column the two equal phase masses \(b,b\) have identical cumulative intervals since their two cumulative starting values agree. More explicitly, the common centre implies that equal masses have identical intervals, including if all three are equal. Consequently the unique crossing occurs in the exceptional phase of mass \(u>b\), with \(2|x-t|\ge b\). Its potential just before the column is \(-(u-b)^2/8\). Substituting \(y=u/2+x-t\) into the exact cost, its excess over \(1/72\) is at most
\[
 \frac{u^2-4(x-t)^2-(u-b)^2}{8}
 \le \frac{b(u-b)}4 .
\]
Writing \(D=u-b\), the latter is \(D(p-D)/12\le p^2/48\), where \(p=u+2b\). In particular the following independent bound holds for any largest full mass \(\mu\):
\[
                      \beta\le \frac1{72}+\frac{\mu^2}{48}.
\]
For only one crossing column one may use the stronger denominator 72 on the correction. Set \(\mu=0\) if there are no full columns.

If any full column has mass \(p\ge1/2\), the [arbitrary heavy six-cycle bound](Arbitrary-heavy-six-cycle.md) gives \(399/20000\). If all full masses are at most \(1/2\), we have the stronger bound \(369/20000<1/54\). To prove it suppose first \(\alpha\le41/100\). Immediately before and after any full column, moving the cut gives three independent phase classes of masses \(1/3+(m_i-m_{i+1})/2\) and \(1/3-(m_i-m_{i+1})/2\). Therefore \(D\le2(\alpha-1/3)\le23/150\). In the two-crossing case, since \(s(1/2-s)\) increases on \([0,23/150]\),
\[
 \beta\le\frac1{72}+
       \frac{(23/150)(1/2-23/150)}{12}
       =\frac1{72}+\frac{299}{67500}<\frac{369}{20000}.
\]
In the one-crossing case \(1/72+(1/2)^2/72=5/288\) already suffices. If \(\alpha\ge41/100\), Razborov's Theorem 3.6 gives at most \(\alpha(1/2-\alpha)/2\le369/20000\) for \(\alpha\le1/2\), and a larger independent set contains an independent half. For finite graphs the standard concave two-coordinate rounding gives the floor half. [Razborov, *More about sparse halves in triangle-free graphs*](https://people.cs.uchicago.edu/~razborov/files/halves.pdf).

This settles every regular saturated cyclic support, including mixed supports with unbalanced full columns and partial runs. The only degrees used in the prefix identity are the degrees of occupied sites. For nonregular occupied sites, the two unchanged cumulative masses at a singleton may differ; the displayed identity then requires a correction.

The integer replayer `verify_regular_cyclic.mjs` builds regular weighted graphs using positive column capacities, then recomputes their degrees and the three true half costs from the original cyclic differences. It checks the potential at each prefix, including interior points and instances in which two distinct full columns contain crossings.
