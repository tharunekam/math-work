# A successful inexpensive single-cycle compression needs local four-cycles

Let \(G\) be finite, triangle-free and vertex-critical of chromatic number \(k\ge3\). Mark an induced five-cycle \(D\), write \(S=N_G(D)\setminus D\), and let \(H\) be its single-cycle compression. Use the three host types and the obstructing edge test of SINGLE_CYCLE_CHROMATIC_CHANGE.md.

Suppose no vertex of \(D\) lies on any four-cycle of \(G\). There is no type-2 host. Its two cycle neighbors would already share a vertex on the cycle, making a four-cycle with the host. Each member of \(S\) therefore has a unique cycle neighbor. If \(x,y\in S\) are adjacent, their cycle neighbors are distinct by triangle-freeness. They cannot be consecutive on the cycle, since their edge together with \(xy\) would lie on a four-cycle. For fixed \(x\), at most one neighbor in \(S\) can belong to each of the two remaining possible terminal neighborhoods. Two would form a four-cycle with \(x\) and that terminal. Thus \(G[S]\) has maximum degree at most two. All obstructing edges are type \(1,1\), so their number is at most \(|S|\).

Consequently, if \(|S|<\binom{k-1}{2}\), the two-color-class repair gives \(\chi(H)=k\). In particular, on a minimum witness of order \(h(k)\), any five-cycle with all cycle degrees at most \(16h(k)/k\) has \(|S|\le80h(k)/k=O(k\log k)\). For sufficiently large \(k\), an increase from compressing this single cycle requires a four-cycle through at least one of its five vertices. The uniform packing theorem does not determine whether its cycles satisfy that requirement.

There is also a bound without the four-cycle prohibition. Let \(\lambda\) be the maximum number of common neighbors of two distinct vertices of \(G\), and \(\Delta\) the maximum degree. Write \(S_1,S_2\) for the exterior hosts of types 1 and 2. A type-2 host belongs to a unique pair of nonadjacent cycle vertices. The pair already has a common cycle neighbor, so \(|S_2|\le5(\lambda-1)\). All obstructing edges incident to \(S_2\) number at most \(\sum_{v\in S_2}d(v)\). For \(x\in S_1\), its neighbors in \(S_1\) must be attached to one of the four other terminals; each terminal has at most \(\lambda\) common neighbors with \(x\). Counting each type \(1,1\) edge twice gives
\[
 b(D)\le\sum_{v\in S_2}d(v)+2\lambda |S_1|
 \le 5(\lambda-1)\Delta+2\lambda\sum_{v\in D}d(v)
 \le (15\lambda-5)\Delta .
\]
Here \(b(D)\) is the total number of obstructing edges. The cycle itself ensures \(\lambda\ge1\). Thus if \((15\lambda-5)\Delta<\binom{k-1}{2}\), every single-cycle compression of \(G\) is \(k\)-colorable. In particular this holds eventually on any sequence of vertex-critical \(k\)-chromatic graphs with \(\lambda\Delta=o(k^2)\). These conclusions concern a single moving five-cycle. They do not give an upper bound for \(h(k+1)\).
