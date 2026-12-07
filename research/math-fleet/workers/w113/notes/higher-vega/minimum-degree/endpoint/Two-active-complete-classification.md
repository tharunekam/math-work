# Classification of all tight-six graphs with exactly two active diagonals

Let a finite maximal triangle-free graph have minimum degree \(n/3\) and six tight landmarks inducing a cycle. If exactly two of the matching outer diagonals \(A_i\)–\(B_i\) are nonempty, its internal core is bipartite. Consequently **every such graph is precisely a blowup of the fixed regular sixteen-site graph**, with the one-parameter weights in the [complete structural identification](Two-active-bipartite-classification.md). There is no restriction on the sign of \(h=1/3-\sum t_i\). Its [exact normalized half energy](Two-active-passive-split-sixteen.md) is
\[
  \frac{18+6u-4u^2}{1296}\le\frac1{64},\qquad
  u=36t-3,\qquad t=t_0=t_1=t_2 .
\]

## Internal counts and the actual degree guards

Rotate so indices \(0,1\) are active and \(2\) is passive. Use raw integer core counts \(U_i=|X_i|\), \(W=\sum U_i\). The usual actual outer masses are \(t_i=U_i/n-h\). Write \(M_i\) for the minimum number of vertices covering the local outer diagonal, so \(M_0,M_1\ge1,\ M_2=0\).

Each outer vertex has an internal neighbor, since it and the designated opposing landmark are nonadjacent and their only possible common-neighbor type is their own internal phase. Thus all phases are nonempty. All three pairs of internal phases have an edge, since if a pair \(X_i,X_j\) were anticomplete, their vertices would have to miss at least \(U_j+M_i\) and \(U_i+M_j\) among possible neighbors, against missing budgets \(U_i,U_j\). Adding these inequalities contradicts \(M_i+M_j>0\). At any edge of \(X_j,X_k\), the two endpoints' nonneighborhoods cover \(X_i\). Therefore \(U_i-U_j-U_k+M_j+M_k\le0\). Also \(U_i\ge2\) for every \(i\), by the ordered [cover budget \(\sum M_i\le\min U_i\)](https://github.com/tharunekam/math-work/commit/43e77d580386d41977446511ac22ef7e79573561), whose sole exceptional ordering has only one active phase.

The threshold word represents all internal adjacencies; every cross-phase pair includes an active phase, ruling out ties across phases. With \(c_j\) the number of earlier \(X_j\) vertices, put \(Z_j=c_j+U_{j-1}\). It starts at \(U_{j-1}\) and ends at \(U_j+U_{j-1}\). If a vertex of phase \(i\) misses \(L\) matching outer vertices, its minimum degree gives \(Z_{i+1}\ge Z_{i-1}+L\). Indeed its core degree is \(c_{i+1}+U_{i-1}-c_{i-1}\), and the normalized-degree identity \(n/3-2nt_i=W-2U_i\) gives the lower bound \(W-2U_i+L\) on this core degree.

## The two disjoint internal neighborhoods of one matching edge

In each active phase choose any actual matching edge. Order the horizontal degrees of its endpoints as \(P_i\ge Q_i\). Each endpoint needs at least \(U_i\) neighbors in its own triple, and their internal neighborhoods are disjoint, so \(P_i+Q_i\ge U_i\). Both horizontal degrees are positive. Each endpoint has an internal neighbor; this neighbor misses its whole horizontal neighborhood and misses at least one endpoint of an edge between the two other core phases. Its total missing budget is \(U_i\). Hence \(P_i\le U_i-1\) and \(Q_i\ge1\). All these statements hold independent of \(h\).

The higher endpoint has at least \(U_i-P_i\) internal neighbors, each missing at least \(P_i\) outer vertices. Their earliest and latest positions give two marked instants with that guard, between which \(Z_i\) increases by at least \(U_i-P_i\). The two instants for the lower endpoint similarly have guard \(Q_i\) and span at least \(U_i-Q_i\). Further, between the earliest opening of either neighborhood and the latest closing of either neighborhood, \(Z_i\) increases by at least \(2U_i-P_i-Q_i\), since these actual neighborhoods are disjoint. These bounds allow the two marked intervals to overlap in time. Use the instants immediately before the first and after the last selected vertex, which preserves the guard because only that phase's own coordinate changes at a vertex. Equal boundary instants in different sequences can be ordered with zero increment.

## Excluding a shortest odd cycle

If the core were nonbipartite, its shortest odd cycle would have word a cyclic relabeling of \(02102\) or \(0120120\). The [periodic-host note](Active-core-periodic-hosts.md) proves the length bound: between any two phases its cycle edges form a bipartite graph of nested neighborhoods and maximum degree two, hence at most three edges unless the induced cycle is a square. A nine-cycle would have exactly three vertices in each phase, which gives its first vertex at least three neighbors. The six listed words are independently verified by enumerating all five- and seven-letter words. No restriction on \(h\) enters these arguments.

If the length is \(n_c\) and phase \(i\) occurs \(k_i\) times, every core vertex meets the shortest odd cycle at most twice (three neighbors yield a shorter odd cycle through an odd gap). The cycle vertices from phase \(i\) have core degree at least \(W-2U_i+\mathbf1_{i<2}\). Thus a further necessary physical row is
\[
     \sum_{i=0}^2 (n_c-2-2k_i)\,U_i+k_0+k_1\le0 .
\]

Interleave each of the six possible cycle words with the opening and closing marks of the two higher-degree neighborhoods. This gives 8,208 possible orders. The coarse certificate checks them using only \(2P_i\ge U_i\), their two endpoint guards, their individual spans, and the cycle row. It derives an explicit positive constant bounded above by zero in 8,191 orders. For the other seventeen, interleave the four lower-neighborhood marks with that order, now using the individual and combined spans and the genuine \(P_i,Q_i\) bounds. There are 72,930 refinements. Every one has the same kind of exact integer contradiction. A cycle occurrence and a mark can refer to the same physical vertex; it is legal to apply both guards without a change of its two other coordinates.

The file `two-active-nonbipartite-certificates.json` shares the same short contradiction across any orders containing all its premises. The independent Python checker enumerates the orders from scratch and propagates all affine lower bounds through the physical guards and interval spans. It checks that all terms of at least one registered contradiction are present in each required order, and that each positive integer combination cancels every variable while leaving a positive constant. There are 35 coarse and 306 refined combinations. This excludes a nonbipartite core and proves the classification.
