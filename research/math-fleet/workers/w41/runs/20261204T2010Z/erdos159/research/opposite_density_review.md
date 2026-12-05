# Density in iterated opposite sets

Let \(G\) be a finite triangle-free and four-cycle-free graph, \(a=\alpha(G)\), and \(n=|V(G)|\). For \(e=uv\), \(O_e(G)\) consists of the vertices opposite \(uv\) on a pentagon. Restricting to an induced subgraph can only shrink this set.

## The recursive bound

For a graph \(H\) define its depth to be zero if it has no pentagon; otherwise it is \(1+\max_{e:O_e(H)\ne\varnothing}\operatorname{depth}(H[O_e(H)])\). Depth is finite and monotone under induced subgraphs. Indeed, for any inherited edge, every old pentagon of the smaller induced graph also belongs to the larger graph, and one can recursively retain the same descendant choices. The child excludes both endpoints of its pivot.

For a graph \(K\) with minimum degree \(\delta\ge1\), independence \(a_K\ge2\), and at least one edge, put \(b=a_K-1,\ x=\delta-1\), and \(c=\max_e|O_e(K)|\). The root-to-edge estimate in the global-incidence note gives
\[
(x+1)x^2\le b(x+c),\qquad x\le b. \tag{1}
\]
The latter inequality uses the independent neighborhood of a minimum-degree vertex. Every nonempty child has independence at most \(b\), since an independent subset extends by one endpoint of \(e\). A graph of independence one has at most two vertices here and needs no division by \(b\).

For every integer \(r\ge0\),
\[
\operatorname{depth}(G)\le r
\quad\Longrightarrow\quad
n\le4a^{\,2-1/(2\cdot 3^r)}. \tag{2}
\]
At depth zero each second sphere is independent, since its edges are precisely the pentagons through its root. An induced subgraph of minimum degree \(\delta\ge1\) therefore satisfies \(\delta(\delta-1)\le a-1\) by adjoining the root. All induced subgraphs have minimum degree at most \(1+\sqrt a\). A degeneracy ordering colors \(G\) in at most \(2+\sqrt a\) colors and each color class has at most \(a\) members. This proves (2) at exponent \(3/2\), including the empty graph separately.

Suppose (2) holds at exponent \(p\) one level lower. In every induced subgraph \(K\) of a graph of depth at most \(r+1\), each nonempty \(O_e(K)\) has order at most \(4a^p\). From (1) one gets \(x^3\le b^2+bc\le5a^{p+1}\). Isolated vertices and subgraphs with independence at most one satisfy the resulting degree bound directly. Degeneracy coloring now gives
\[
n\le a(2+5^{1/3}a^{(p+1)/3})\le4a^{(p+4)/3}.
\]
Thus the deficit of the exponent from two is divided by three each time. Equivalently, starting from order \(a^{2-\varepsilon}\), the elementary extraction typically guarantees child order on the scale \(a^{2-3\varepsilon}\). Precisely, the parent has an induced core of minimum degree at least \(\lceil n/a\rceil-1\), by degeneracy coloring. Use (1) on that core and take a maximum-load edge. If \(x\ge\sqrt{2b}\), its child has order at least \(x^3/(2b)\). This extracts a concrete nonempty child wherever that lower bound is positive.

There is additional independence cost across levels. If \(w\) survives \(s\) levels, each of the \(s\) pivots has a left and right label adjacent to \(w\). At level \(i\), these two vertices are outside the corresponding child and inside its parent. They are distinct, and the different layers are disjoint. Consequently \(d_G(w)\ge2s+d_{\rm child}(w)\). If two adjacent vertices \(w,y\) survive, the sets \(N_G(w)\setminus\{y\}\) and \(N_G(y)\setminus\{w\}\) are disjoint, jointly independent sets by triangle- and four-cycle-freeness. Thus
\[
4s+d_{\rm child}(w)+d_{\rm child}(y)-2\le a.
\]
In a chain of depth \(r>0\), the last pivot edge survives \(s=r-1\) levels and belongs to a pentagon at that stage; each endpoint has degree at least two there. Hence \(4r-2\le a\). This linear depth limit is insufficient to make (2) give a fixed power saving without further hypotheses.

## A maximum-load critical edge with independence drop exactly one

The following construction preserves arbitrary seed subgraphs in the opposite set. Its independence drop at the unique maximum-load edge is exactly one even at arbitrarily large minimum degree.

Take any nonempty seed \(H\) of girth at least five, of order \(h\). For a prime \(p\), form a reservoir \(R\) from the bipartite affine incidence graph with lines \((m,b)\) and points \((x,y)\) over \(\mathbb F_p\), joining a point to a line if \(y=mx+b\). Delete the point \((0,0)\). Two distinct points share at most one line, so \(R\) is four-cycle-free. Its minimum degree is \(p-1\). The assignment \((x,y)\mapsto(x,y-x^2)\) matches all surviving points to different lines and leaves the line \(f=(0,0)\) unused. Writing \(F\) for all \(p^2\) lines, this matching proves \(\alpha(R)=|F|\), attained by the line class. Require \(h\ge2p^2-1\); disjoint seed copies can achieve this without changing minimum degree or order-to-independence ratio.

Choose \(t>2h\). Add adjacent poles \(u,v\), left arms \(L_{i,s}\) and right arms \(R_{j,s}\) for \(0\le i,j<t,\ 0\le s<h\). Join \(u\) to all left arms and \(v\) to all right arms. In each cell \((i,j)\), put a fresh copy of the seed or reservoir. Each cell vertex with label \(s\) meets exactly \(L_{i,s},R_{j,s}\), in addition to its own within-cell neighbors. Labels are injective in each cell. Arithmetic in the block coordinates is modulo \(t\).

* A cell of shift \(j-i=s\), \(0\le s<h\), is a reservoir; label its spare line \(f\) by \(s\) and use it to match the left arm \(L_{i,s}\).
* A cell of shift \(j-i=h+s\), \(0\le s<h\), is also a reservoir with \(f\) labelled by \(s\); match the right arm \(R_{j,s}\) to it.
* All remaining cells contain seed copies using all \(h\) labels.

The graph has girth at least five. A triangle or four-cycle inside a cell is already excluded. A short cycle using one arm and otherwise cell vertices would need two distinct neighbors of that arm in the same cell, contrary to injectivity. A four-cycle through two arms and no poles needs two cell vertices meeting the same arm pair (or two same-side arms at one cell vertex), which the coordinates preclude. A four-cycle through a pole and no pole edge requires an old vertex meeting two same-side arms. A cycle containing the pole edge needs at least four more edges to return. These cover all cases.

Every cell vertex belongs to \(O_{uv}\), and no arm does. The induced opposite graph is precisely the disjoint union of \(t^2-2ht\) seed copies and \(2ht\) reservoirs. Put
\[
B=(t^2-2ht)\alpha(H)+2ht\,p^2.
\]
The union of the matchings from all reservoir points and from all arms into reservoir lines is a matching covering all those points and arms. Therefore an independent set takes at most the total number of reservoir lines from these matched parts, at most \(\alpha(H)\) per ordinary block, and at most one pole. Conversely, all reservoir lines, a maximum independent set from each seed, and \(u\) attain \(B+1\). Hence \(\alpha(G[O_{uv}])=B,\ \alpha(G)=B+1\). Deleting \(uv\) allows both poles together and shows \(uv\) is independence-critical. This only requires the distinguished edge to be critical.

The number of pentagons through \(uv\) is \(N_0=(t^2-2ht)h+2ht(2p^2-1)\). For an edge \(uL_{i,s}\), every pentagon uses exactly one of the at most \(t\) cell vertices \(w\) adjacent to this arm. The return is either via the right arm of \(w\) and \(v\), or via one of its at most \(h-1\) cell neighbors and that neighbor's left arm. A return via another cell vertex sharing the right arm of \(w\) cannot reach \(u\) in the remaining step. Thus \(uL_{i,s}\) has load at most \(th\), as do right pole-arm edges. An arm-to-cell edge has load at most \(t(h+1)\) and a cell-to-cell edge at most \((h+1)^2\), by the product of the nonendpoint degrees of its endpoints. Consequently \(uv\) is the unique maximum-load edge for all sufficiently large \(t\) with \(h,p\) fixed. The minimum degree is at least
\[
\min\{\delta(H)+2,\ p+1,\ t-2h+1\}.
\]
This can tend to infinity by using increasing primes and seeds of increasing minimum degree; for instance take sufficiently many incidence-graph copies. The seed-to-opposite-set and seed-to-ambient order-to-independence ratios both tend to \(h/\alpha(H)\) as \(t\to\infty\) with seed and reservoir fixed.

Thus maximum pentagon load, arbitrarily large absolute minimum degree, and criticality of that edge do not force an independence drop larger than one there. This construction does not supply a near-quadratic graph, a graph with all edges critical, or a counterexample to a better choice of child when a near-extremal global order is assumed. No unrestricted power saving results from (2) alone.

## Finite replay

Run `PYTHONDONTWRITEBYTECODE=1 python3 opposite_density_check.py` from this directory. The script computes exact depth and independence on the enumerated small graphs and four larger examples, including a suspended pentagon of depth two. For the suspension with Petersen seed, \(p=2,t=23\), it constructs every edge, checks all common-neighbor and triangle conditions, verifies the matching and compares every incident pole-edge load with the pivot; all other edges are checked via the product bound. Its independence numbers are certified by the explicit matching and independent sets, rather than by maximum-independent-set search on the entire suspension. The JSON stores the resulting counts.
