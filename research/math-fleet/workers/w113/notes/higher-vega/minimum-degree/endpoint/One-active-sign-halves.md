# Sparse halves for one active outer diagonal and two small passive pairs

Use the physical six-slot masses $T=t_0$, $p=t_1$, $q=t_2$, $J=p+q$, $h=1/3-T-J$ and $x_i=t_i+h$. Suppose only the matching diagonal $A_0$–$B_0$ is active and the opposite internal pair $X_1$–$X_2$ has an edge. The phase-rigidity theorem ensures $T\le1/6$. Assume $h>0$. There is an actual half of unordered energy bounded by
$$
 \frac J6+\frac T2\bigl(1/6+\max(p,q)\bigr)\le 1/72+J/4.
$$
Consequently every such graph with $J\le11/450$ is sparse. When $p=q$, the same formula suffices through $J\le11/375$. This allows unequal fibers and arbitrary weights of the designated landmarks.

## Two actual bipartite graphs determine four signs

Set $P=(A_0,B_0)$, $Q=(X_1,X_2)$ and $S=X_0$. No edge joins any $P$ side to any $Q$ side. Nonisolated vertices of the first bipartite graph have matching degree at least $h$. To see this, the endpoints of each edge have disjoint vertical neighborhoods in $S$, and each endpoint requires local degree at least $T+h$. Their matching degrees must sum to at least $T+h$, and each is at most $T$. Thus the isolated mass on each side is at most $T-h$. For any $w\in S$, one of its $P$-side neighborhoods has mass at most $T-h$. If a side seen by $w$ contains only isolated vertices, use it. If both sides contain nonisolated neighbors, any such neighbor forbids its full matching neighborhood on the opposite side.

An endpoint in $X_1$ needs at least $1/3-2p$ of local degree into $X_2\cup S$, and an endpoint in $X_2$ needs at least $1/3-2q$ into $X_1\cup S$. On an edge between them their $S$ neighborhoods are disjoint, so their horizontal degrees sum to at least $2/3-2J-x_0=x_0$. Thus every nonisolated vertex in $X_j$ sees all but at most $D=x_1+x_2-x_0=1/3-2T$ of the opposite side. The isolated mass in either side is at most $D$, as witnessed by one nonisolated vertex on the other side. Exactly as above, each $w\in S$ sees at most $D$ mass in one $Q$ side.

Assign $w$ to one choice of a $P$ and a $Q$ side in which its total neighborhood has mass at most $(T-h)+D=J$. Assign each of the four outer corner classes $A_1,B_1,A_2,B_2$ to the pair of sides to which it has no edges. The four classes have distinct signs. All four are disjoint from $S$ in the sense that no edge joins them to $S$. Two corner classes with the same $Q$ sign have no edges between them; they belong to the same passive matching index.

## A half contained in one sign column

For a chosen $Q$ side $X_k$ let $\lambda$ be the other passive outer mass. Both corner classes in its sign column have mass $\lambda$. Starting with one $P$ side and $X_k$ supplies $T+x_k=1/3-\lambda$, so the required categorical fill is $R_k=1/6+\lambda$. The two required fills sum to $1/3+J$, exactly the combined mass $|S|+2J$ of the categorized population.

Therefore one column has at least its required $R_k$. Its heavier row supplies at least $R_k/2$. Choose the $P$ side of that row and include all of this side and of $X_k$. Take as much as possible of the heavier category, including all of its free corner of mass $\lambda$, and fill the remainder only from the other category in the same column. The selected categories induce no edges. At most $R_k/2$ selected mass has a differing $P$ sign, costing at most $T$ extra per unit. At most $R_k-\lambda=1/6$ of the selection lies in $S$ and incurs leakage $J$. These estimates give the stated bounds. For ordinary graphs pairwise mass transfers give an integral floor-half as usual.

## A separate larger-mass range

Let $p\ge q$ and $1/6\le J=p+q\le6/25$ with $p,q\le1/6$. This part does not require $h>0$ or an edge between $X_1,X_2$. Take $X_0$ and both passive $A$ classes, of combined mass $1/3$. Take also all $B_1$ of mass $p$ and $1/6-p$ from $B_2$. The two matching diagonals are absent, so the only possible edges cost at most
$$
 p q+p(1/6-p)=p(1/6+J-2p)\le J/12\le1/50.
$$
The first inequality follows from $p\ge J/2$ and $J\ge1/6$. At $T=1/6$ and $J>6/25$ the outer parity class has mass $T+J>2/5$, giving the known independent-set criterion. Thus all $T=1/6$ cases with $J\ge1/6$ admit sparse halves. The [exact arithmetic replay](one-active-sign-halves.json) checks the incidence signs and rational constants.
