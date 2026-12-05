# Row and row-pair stability near the covered-square bound

Let $n=t^2$, $t\ge2$, and let $G$ be a square-free edge set of $Q_n$
that meets every coordinate square. Write $B=2^{n-2}$,
$\delta=(n+t)B-|E(G)|$, and $k_i=e_i-B$, where $e_i$ is the number
of positive edges in direction $i$. Let $A_{ij}$ be the number of
squares in directions $i,j$ with exactly two opposite positive edges,
$A_i=\sum_{j\ne i}A_{ij}$, and $A=\sum_{i<j}A_{ij}$. Write $X_i(x)$
for the edge sign at $x$ and $D(x)=\sum_i X_i(x)$.

On each $i,j$ square the sum of the four corner products $X_iX_j$
is $-4$ on an alternating square and zero otherwise. Thus
$\sum_x X_iX_j=-4A_{ij}$, while $\sum_x X_i=4k_i$. Expanding the
second moment and using $\sum_i k_i=tB-\delta$ gives
\[
 \sum_x(D(x)-t)^2=8(t\delta-A).
\]
In particular, $A\le t\delta$. Since $D-t$ is even, the number of
vertices with $D\ne t$ is at most $2(t\delta-A)$ and
$\sum_x|D(x)-t|\le4(t\delta-A)$.

The same corner identity, applied to one direction at a time, yields
\[
 \frac14\sum_x X_i(x)(D(x)-t)=B-A_i-tk_i.
\]
Consequently $|B-A_i-tk_i|\le t\delta-A$. Since $0\le A_i\le A$,
\[
 \boxed{\quad |e_i-(B+B/t)|\le\delta \qquad\text{for every } i. \quad}
\]
Thus an overall loss of $\delta$ edges bounds the absolute deviation
of every row from its ideal size by $\delta$ edges.

Let $P_{ij}$ count vertices incident to positive edges in both directions
$i,j$. Expanding $(1+X_i)(1+X_j)/4$ gives
\[
 P_{ij}=B+k_i+k_j-A_{ij}.
\]
In particular $|P_{ij}-B(1+2/t)|\le2\delta+A_{ij}$. For all but at
most $t\delta$ unordered direction pairs, the bound is $2\delta$. At
equality these identities make the multisets of positive directions
at the vertices a two-design, with block size $(n+t)/2$, replication
$2B(1+1/t)$, and pair multiplicity $B(1+2/t)$.

When $t$ is not a power of two and $\delta=1$, writing $B=qt+r$ with
$1\le r<t$, the row bound forces every $k_i$ to equal $q$ or $q+1$.
Their exact sum implies precisely $tr-1$ of the $n$ rows attain $q+1$.
These are necessary conditions; existence of such a covered graph is
unresolved here.
