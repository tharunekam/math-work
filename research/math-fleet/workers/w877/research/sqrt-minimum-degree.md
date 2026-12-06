# Reducing the Ramsey problem to exact packing ratio and square-root minimum degree

Let $G$ be a nonempty finite graph without a four-cycle, and write $n=|V(G)|$ and $a=\alpha(G)$. Write $b(J)$ for the largest number of vertex-disjoint pentagons in $J$ with no edges between different pentagons. Fix rational $r>2$ and real $\varepsilon>0$. There are constants $c,C>0$, depending only on $r,\varepsilon$, and a 2-connected four-cycle-free graph $H$ such that

$$
\alpha(H)=r b(H),\qquad
c\sqrt{\alpha(H)}\le\delta(H)\le\Delta(H)\le\varepsilon\alpha(H),\qquad
\alpha(H)\le Ca,\qquad n\le |V(H)|+2a^{3/2}.
$$

Triangle-free input gives triangle-free output. For every $s\ge3/2$, an order bound $|V(H)|=O(\alpha(H)^s)$ restricted to this class implies the same bound on all inputs of that class of girth restrictions. For $s<3/2$ it gives exponent $3/2$ on all inputs. In particular a fixed subquadratic saving on the restricted triangle-free graphs suffices for Erdős 159 through the registered triangle-free reduction. The saving itself remains open.

## Removing low-degree vertices

Set $h=\max(2,\lceil\sqrt a\rceil)$, so $\sqrt a\le h\le2\sqrt a$. While a vertex has degree less than $h$ in the current induced graph, record it and remove its closed neighborhood. The recorded vertices are independent in $G$. At most $a$ steps remove at most $ha$ vertices. The remaining induced graph $G_0$ is empty or has minimum degree at least $h$. Put $a_0=\alpha(G_0)$ and $b_0=b(G_0)$, with zero for the empty graph. We have $2b_0\le a_0\le a$. Four-cycle exclusion forbids chords on a five-cycle.

## Adding pentagons with large minimum degree

Let $t$ be the positive denominator of $r$ and set $e=r-2$. Choose an integer $L$ sufficiently large in terms of $r,\varepsilon$. We can require $L\ge3000(1+1/e)$, $3/(rtL^2)\le\varepsilon$ and $2/(rtL)\le\varepsilon$. By Bertrand's postulate there is an odd prime $L\sqrt a\le q\le(2L+2)\sqrt a$.

Construct the following graph $P$. Each affine function $f(x)=ux+v$ over the field of $q$ elements indexes a separate pentagon. An outside vertex $(i,x,y)$, for pentagon position $i$, abscissa $0\le x<h$ and field element $y$, sees the core vertex at position $i$ on each pentagon with $f(x)=y$. All outside vertices are independent. The core vertices have degree $h+2$ and the outside vertices degree $q$.

Two outsiders can have a common core neighbor only if they have the same position, and then at most one line goes through the two distinct field points. Cycles of length at most five using one outsider would require two distinct neighbors of that outsider on the same pentagon. A cycle of length four using two outsiders would require two common neighbors. In length five with two outsiders there must be one common core neighbor and an edge joining two other core neighbors. The common neighbor forces the outsiders to have the same position while the latter edge requires different positions. Thus all pentagons are exactly the marked $q^2$, and there is no triangle or four-cycle.

Let $Y$ be the chosen outsiders in an independent set. For each pentagon $f$ let $s_f$ count positions hit by $Y$, and $c_f$ count chosen core vertices. We have $c_f\le2$ and $s_f+c_f\le5$. Counting incidences gives $q|Y|\le h\sum_f s_f$. Consequently
$$
q\bigl(|Y|+\textstyle\sum_f c_f\bigr)
\le5hq^2+(q-h)\textstyle\sum_f c_f
\le q(2q^2+3hq).
$$
Choose two nonadjacent core positions on all pentagons and every outsider of the other three positions. This attains $\alpha(P)=2q^2+3hq$.

For each position the field incidence graph on just two abscissas is the subdivision of $K_{q,q}$, since two different abscissas determine a unique affine function. All core vertices in this position are included. Deleting one vertex leaves the subdivision connected. Every outsider at another abscissa has $q$ distinct core neighbors. The five connected layers are joined in cyclic order by $q^2$ disjoint edges between each consecutive pair, establishing 2-connectivity of $P$.

## Prescribing the independence number

Take $t$ copies of each of $G_0$ and $P$. They jointly have packing number $B=t(b_0+q^2)$. The additional independent-set capacity required to obtain the ratio $r$ is the integer
$$
m=rB-t(a_0+2q^2+3hq)
  =t(e q^2+r b_0-a_0-3hq).
$$
Here $m\ge t(e q^2-a-6q\sqrt a)\ge te q^2/2>3000ta$ by our choice of $L$. Use the $h$-regular bipartite backbone with part size $m$ and shifts of width $W=2p^2$, taking an odd prime $2h<p<4h$. Thus $W\le128a$. Its two parts are $U,V$, and the zero and one shifts give a spanning cycle. [Backbone construction](regular-backbone.md)

In each nonempty connected component of each copy of $G_0$, choose an undirected depth-first spanning tree. Mark every unrooted leaf as an attachment. Rooted leaves are independent, since no edge crosses two distinct depth-first subtrees. If the root has tree degree one it is the only additional attachment; call it special. Each component has at least two distinct attachments. Each nonsingleton component $J$ contributes at most $\alpha(J)+1$ attachments. There are no singleton components because $\delta(G_0)\ge h$ whenever $G_0$ is nonempty. In each copy of $P$ choose two distinct outside vertices as attachments; they are nonadjacent. There are at most $2ta+2t$ attachments in total.

Join every attachment by one edge to a distinct vertex of $U$. Allocate the special roots to one reserved interval of backbone indices and all the other attachments to the other reserved interval. Both intervals can have size $u=2t(a+2)$, since $m>2u+2W+2$. Across intervals backbone distance is at least four. Within one input component, any two adjacent attachments must include its special root and hence lie in opposite intervals. Within a gadget the two attachments are nonadjacent.

After removing a backbone vertex the backbone stays connected and each attached component retains an attachment. Removing a vertex from a gadget leaves it connected with a surviving attachment. After removing a vertex $v$ from an original tree, each surviving component of that tree contains an original unrooted leaf different from $v$; take a vertex of that component farthest from $v$. These observations prove 2-connectivity.

A mixed cycle contains excursions from the backbone into attached pieces. Every excursion has length at least three, since attachment vertices in a piece are distinct and each carries a single attachment edge. Two excursions already cost six edges. With one excursion its distinct endpoints in $U$ have backbone distance at least two. If its length is three, the piece's two attachment vertices are adjacent and their corresponding backbone sites have distance at least four. Thus every mixed cycle has length at least six. All pentagons are internal to the attached pieces, so the maximum packing still has size $B$. No cross-edges were added between packed vertices in different pieces.

The backbone contributes at most $m$ to an independent set. All $m$ vertices in $V$ are compatible with arbitrary independent sets of all pieces, giving $\alpha(H)=rB$. This argument uses only an ordinary perfect matching in the backbone.

## Parameter bounds

All vertices now have degree at least $h$. In any four-cycle-free graph the neighbors of each vertex induce a matching plus isolated vertices, so the original maximum degree is at most $2a$. A vertex in an input piece receives at most one attachment edge. In each affine gadget only the two outside attachment vertices gain an extra edge. A backbone vertex gains at most one. Thus $\Delta(H)\le\max(2a+1,q+1,h+2)$. Since $rtq^2\le\alpha(H)\le rt((2L+2)^2+1)a=Ca$, our choices of $L$ give $\Delta(H)\le\varepsilon\alpha(H)$ and $h\ge C^{-1/2}\sqrt{\alpha(H)}$. The assembly retains all of $G_0$, so the vertices lost in the low-degree removal account for the additive $2a^{3/2}$ term. Alternatively, peel individual vertices of degree below $h$. Their induced graph is $(h-1)$-degenerate and has order at most $192ah/\log_2(4h)$. The rest of the construction applies unchanged. This improves the additive term to $O(a^{3/2}/\log(2a))$. [Logarithmic peeling bound](low-degree-peeling.md)
