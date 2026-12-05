# Large cliques of mutually influential directions are necessary for persistent excess

For a square-free cube graph write \(p_i\) for the density in row \(i\), \(\mu_i=(2p_i-1)_+\), and \(D_{ij}=\Pr_x[f_i(x)\ne f_i(x+e_j)]\) for \(i\ne j\), under the uniform vertex law. For every ordered list of distinct axes \(i_1,\dots,i_m\), the matching estimate in *ordered_rows.md* yields
\[
 \sum_{a=1}^m \mu_{i_a}\ \le\ 1+\sum_{a<b}D_{i_a i_b}. \tag{1}
\]
To apply the stated version with auxiliary direction \(t\), put identical copies of the graph in the two layers of an extra dimension, with no edges between the layers. The enlarged graph remains square-free and translation in the new direction fixes all original rows. All original densities and influences are unchanged.

Fix \(0<\varepsilon<1/2\), put \(m=\lceil2/\varepsilon\rceil\) and \(\tau=1/[m(m-1)]\). Suppose the graph has density at least \(1/2+\varepsilon\). There are \(h\ge\varepsilon n/(1-\varepsilon)\) directions with \(p_i\ge1/2+\varepsilon/2\). Call a pair of these high directions strong if \(D_{ij}>\tau\) and \(D_{ji}>\tau\).

**For each fixed \(k\ge2\), a positive fraction of all \(k\)-subsets of the high directions consist entirely of strong pairs once \(n\) is large.** In particular the influence threshold is independent of \(k\). An explicit fraction is \(1/\binom Rk\), where \(R=R(k,m,m)\) is the ordinary three-color Ramsey number and \(h\ge R\).

To prove this, label each strong pair red. On every other pair select an order \(i\prec j\) such that \(D_{ij}\le\tau\), breaking ties arbitrarily. Color the pair blue or green according to whether the chosen order agrees with or reverses increasing axis labels. Within a blue \(m\)-clique use increasing labels, and within a green one use decreasing labels. In both cases every error in (1) is at most \(\tau\), making its right side at most \(3/2\). The high densities make its left side at least \(m\varepsilon\ge2\). Thus every \(R\)-set contains a red \(k\)-clique. Count pairs consisting of such a red clique and an \(R\)-set containing it to obtain at least \(\binom hk/\binom Rk\) red cliques. Since \(h\) is linear in \(n\), this is also positive density among all \(k\)-subsets, with a constant depending on \(k,\varepsilon\).

**A quantitative one-way dependence class.** Suppose for every pair \(i,j\) one of \(D_{ij},D_{ji}\) is zero. Each pair can then be oriented in an order with zero error. A tournament on \(s\) vertices contains a transitive subtournament of size \(\lfloor\log_2 s\rfloor+1\). To see this, choose a vertex, take the larger of its in- and out-neighborhoods, and insert it at the appropriate end of a transitive sequence from that neighborhood. Induction at powers of two gives the stated bound. If \(\mu_{(1)}\ge\cdots\ge\mu_{(n)}\) are the sorted excesses, apply this to the first \(s\) directions. Equation (1) then implies
\[
 \mu_{(s)}\le \frac1{\lfloor\log_2 s\rfloor+1},\qquad
 p\le\frac12+\frac1{2n}\sum_{s=1}^n\frac1{\lfloor\log_2 s\rfloor+1}.
\]
The latter is \(1/2+(1+o(1))/(2\log_2 n)\). Cyclic orders are allowed. More generally, if for each fixed positive threshold and some fixed \(k\) the graph of mutually influential pairs has \(o(n^k)\) \(k\)-cliques along a sequence, its limiting upper density is at most one half. The result imposes a necessary structure on any unrestricted counterexample and does not exclude graphs with such cliques.
