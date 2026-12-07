# Uniform measured witnesses at every fixed arity

Let \(G\) be a finite maximal triangle-free graph with positive capacities of total mass one. Write \(a=(1/3-\delta(G))_+\). For \(m\ge1\) and any sequence of \(3m\) physical vertices, allowing repetitions, set
\[
 \kappa_m=\mu\{v:\ v\text{ sees at least }m+1\text{ of the marked positions}\}.
\]
Define \(c=10^{-1103},\ R_m=\binom{2m}{m},\ Q_m=\binom{3m}{m}\), and
\[
 \eta=\frac c{18},\quad K=2+\left\lceil\frac{24}{c}\right\rceil,
 \quad N_m=Q_mK^{R_m/2},\qquad D_N=\lceil(N+1)^{(N+1)/2}\rceil.
\]
One explicit sufficient radius is
\[
 h_m=\min\left(10^{-1104},\ \frac{\eta}{3m+1},\
                \frac{1}{12\,000\,000(3m+1)D_{N_m}}\right).
\]
If \(a+\kappa_m\le h_m\) for even one such sequence, then the original minimum physical half edge mass is at most \(1/50\). Equivalently, if \(a\le h_m/2\) and \(\beta(G)>1/50\), *every* \(3m\)-tuple has more than \(h_m/2\) mass seeing \(m+1\) of its positions. For \(m=2\) the direct [six-position bound](Quantitative-six-mark-coverage.md) gives the much larger radius \(10^{-1102}\).

To prove the claim, call vertices seeing exactly \(m\) positions normal, and let \(\tau\) be the total mass outside the normal types. Write \(j(v)\) for its number of witnessed positions. Summing the original marked degrees gives \(\int j\ge m-3ma\). Since each upper-tail point contributes at most \(2m\) above the mean target, we have
\[
 \mu(j<m)\le\int (m-j)_+ \le 3ma+\int(j-m)_+\le3ma+2m\kappa_m.
\]
Thus \(\tau\le3ma+(2m+1)\kappa_m\) and \(a+\tau\le(3m+1)(a+\kappa_m)\).

Were \(\beta(G)>1/50\), [the six-position result](Quantitative-six-mark-coverage.md) would imply every pair of distinct nonadjacent physical vertices has codegree greater than \(c\). The proof of [local packing and genuine twin recovery](Quantitative-nine-twelve-twins.md) applies to every fixed \(m\). Its only combinatorial facts are that the disjointness complement of two disjoint normal \(m\)-sets in \([3m]\) has exactly \(m\) positions, and an outside normal \(m\)-set is disjoint from at most one member of a partition into three such sets. The proof treats *all* exceptions uniformly by their total mass. Here its needed inequalities \(a+\tau\le\eta\) and \(\tau<c/4\) follow from the displayed radius. We sharpen that local packing in two ways.

Fix a partition into three occupied normal types \(A,B,C\). For \(x,x'\in A\), a difference of their \(C\)-rows forces a difference of mass greater than \(c-\tau\) in their \(B\)-rows. Indeed take a distinguishing \(z\in C\), adjacent to \(x\) and missing \(x'\), exchanging \(x,x'\) if needed. The more than \(c\) mass of common neighbors of \(z,x'\) lies in \(B\) except for mass at most \(\tau\). None of it sees \(x\) by triangle-freeness. Interchanging \(B,C\) proves the reverse implication. Consequently \(B\)-row distance smaller than \(c-\tau\) forces exact equality of the \(C\)-rows, which then forces exact equality of the \(B\)-rows. A single code certifies both entire physical interfaces. Coordinates with an absent complementary site are constant by the same codegree argument.

Use the potential bins \([t,t+\eta)\) from the earlier local packing, with \(b=a+\tau\le\eta\). The two rows sharing a bin-and-representative code have \(B\)-distance at most \(4\eta+12b\le16\eta< c-\tau\), so they have equal rows to both other types. In each bin, after the one possible vertex missing no ambiguous edge, all pairwise separated representatives use disjoint \(C\)-sets in \(J_t=[t-b,t+\eta+2b]\), each of weight greater than \(c-\tau\). Thus this bin uses at most \(1+\mu_C(J_t)/(c-\tau)\) representatives. Summing this estimate is sharper than multiplying the uniform per-bin bound by the number of bins. The \(t\)'s are spaced by \(\eta\) and \(J_t\) has length at most \(4\eta\). Therefore any one \(C\)-vertex can enter at most five such intervals, including their boundaries. The total number of codes is at most
\[
 2+\lceil1/\eta\rceil+\frac5{c-\tau}\le2+\lceil24/c\rceil=K .
\]
Here \(c^{-1}\) is integral and \(\tau\le c/18\). A given normal \(A\) has at most \(R_m/2\) unordered complementary pairs \(\{B,C\}\). Two vertices with identical codes for these pairs have identical neighborhoods on all normal vertices. Their remaining row difference is at most \(\tau<c\), forcing actual twins on the whole graph. Thus the sharper result does not require multiplying the row error by the number of coordinates.

Consequently the normal vertices form at most \(N_m\) actual twin classes. The full graph has at most \(N_m+2^{N_m}\) such classes.

Remove the exceptions and renormalize. The surviving minimum degree is at least \(1/3-a-\tau\), the change of the capacity distribution in total variation equals \(\tau\), and the physical sparse-half minimum on the normal graph is at least \(1/50-\tau\). Its quotient is an actual triangle-free host on at most \(N_m\) vertices. The [finite-host inverse](../Below-one-third-bounded-hosts.md) gives a five-cycle map on that whole graph since \(a+\tau\le1/(12\,000\,000D_{N_m})\) and \(\tau<10^{-6}\). Removing from the original graph only edges incident to the exception set costs at most \(\tau\), so the [one-sided restoration theorem](../One-sided-edit-neighbourhood.md) yields the required physical half on the original graph.

For these sharper estimates, the number of decimal digits in the respective normal-host upper bounds for nine and twelve positions is \(11046\) and \(38657\). On the 41 residual [near-cubic normal support masks](Nine-nearcubic-marks.md), at most three unordered pairs can vary, yielding \(18K^3\) with \(3315\) digits. The exceptional-incidence and finite-host determinant arguments are unchanged.

[Independent integer checks](verify_uniform_marked_coverage.mjs) · [Replay](uniform-marked-coverage-replay.json).
