# Empty squares and detours along one direction

For a missing edge $h$ in direction $i$, write $J(h)$ for the transverse axes of its empty incident squares and $D(h)$ for the axes of its three-edge detours. Translation of $h$ by axis $j$ is $h+j$. Both sets are empty by convention on retained edges. Let $a_k$ be the fraction of two-faces having exactly $k$ retained edges and let $p$ be the edge density of the square-free graph.

## The local orientation

Suppose that no two-edge square occurs in the three-face determined by $h,i,j,k$, where $j\in J(h)$ and $k\in D(h+j)$. Then $k\in J(h)$, and $j\notin D(h+k)$.

To see this, let $x,x+i$ be the endpoints of $h$. The $i,j$ square there is empty. The detour on axis $k$ gives the two $k$-edges at $x+j,x+i+j$ and the retained site $h+j+k$. At $x$ the $j$-edge is missing. In the $j,k$ square there, one side is present and the $j$-edge at $x$ is absent. Its other two bits must agree, since otherwise the square has two edges. The same reasoning at $x+i$ gives another equal pair. Write $s$ for the sum of these two common bits and the bit of $h+k$. The $i,k$ square at $h$ and the $i,j$ square at $h+k$ have $s$ and $s+1$ retained sides respectively. The only consecutive integers both in $\{0,1,3\}$ are $0,1$. Hence $s=0$, so the first square is empty. If $j$ were also in $D(h+k)$, the $j,k$ square at $x$ would have its two root sides absent and both opposite sides present. This is excluded.

In a square-free graph without two-edge squares the relation $j\to k$ defined by $j\in J(h)$ and $k\in D(h+j)$ is therefore an oriented graph on $J(h)$ with no pair of opposing arcs. Thus
$$
 \sum_{j\in J(h)} |D(h+j)|\le \binom{|J(h)|}{2}.
$$
In particular a saturated graph in this class has $|J(h)|\ge3$ whenever $J(h)$ is nonempty. The opposite missing edge at each $j\in J(h)$ has a detour, so every vertex of the oriented graph has positive outdegree.

## An inequality with error controlled by two-edge faces

For a uniformly sampled missing edge put $e=|J(h)|/(n-1)$ and $d=|D(h)|/(n-1)$, and write bars for their expectations. For every square-free graph, $n\ge2$ and $p<1$,
$$
 \operatorname{Var}(e)-2\operatorname{Cov}(e,d)
 \ \ge\ \bar e\left(2\bar d-\bar e+\frac1{n-1}\right)
       -\frac{12(n-2)a_2}{(n-1)(1-p)} .
$$

In the sum over all cube edges, translating $h$ along $j\in J(h)$ is an involution, so the total directed arc count equals $\sum_h |J(h)|\,|D(h)|$. A three-face with a two-edge square can cost at most two arcs for each of its twelve choices of distinguished edge. Every two-edge square lies in $n-2$ three-faces, giving the unnormalized bound
$$
 \sum_h |J(h)|\,|D(h)|\ \le\ \sum_h\binom{|J(h)|}{2}
              +24(n-2)\#\{\text{two-edge squares}\}.
$$
Divide by the number of missing edges and by $(n-1)^2$, then expand the moments to obtain the displayed variance bound. There are $(n-1)/4$ squares per cube edge.

Counting the four incidences of each empty square and the unique missing side of each three-edge square gives $\bar e=a_0/(1-p)$ and $\bar d=a_3/(4(1-p))$. Consequently
$$
 2\bar d-\bar e=\frac{4p-2+a_1}{2(1-p)}.
$$
On any sequence with $p\ge1/2+\delta$ for fixed $\delta>0$ and $a_2\to0$, the variance of $e$ stays bounded away from zero. The signed-degree moment gives $\liminf a_0\ge4\delta^2$. The term $\bar e(2\bar d-\bar e)$ is therefore bounded below by a positive constant. The left side is at most $\operatorname{Var}(e)+\sqrt{\operatorname{Var}(e)}$, since $0\le d\le1$. Also $p\le3/4$ by averaging squares, so the error vanishes.

In particular, if a super-half density-maximizing sequence has vanishing frequency of negative cycles of length at most eight on four-faces, then its missing edges must exhibit this dispersion. The rooted triangle result in *fixed_negative_cycle_obstruction.md* implies $\lim_{\eta\downarrow0}\limsup t_\eta=0$, where $t_\eta$ is the fraction of all edges missing with fewer than $\eta n$ detours. Otherwise a diagonal subsequence of low-detour edges of positive density would produce positive frequency of negative six-rims. On a two-edge square with both holes above the cutoff, assign the two holes two distinct outside detour axes. With probability at least $(\eta-1/n)_+^2$ the new four-face contains the resulting negative eight-cycle, by the sign of the original square and the two detour reversals. The fraction of squares incident to any edge below the cutoff is at most $4t_\eta$. Taking $n\to\infty$ and then $\eta\downarrow0$ gives $a_2\to0$, as required.

Run `node empty_detour_orientation.js` and compare stdout with `empty_detour_orientation.json`. The replay checks 34,824 rooted three-face tests across all 2,902 square-free three-cubes, including every allowed local orientation, and verifies the unnormalized variance inequality and the incidence involution. This is a mathematical inequality with finite replay. The cofinal unrestricted inequality remains open.
