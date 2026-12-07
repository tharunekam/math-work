# Grafting any two finite B₃ blocks of comparable diameter

Suppose $F,B\subset[0,T]\cap\mathbb Z$ are nonempty $B_3$ sets, with $m=|F|$ and $n=|B|$. Let $D_1=(F-F)\cap\mathbb N_{>0}$ and $D_2=(2F-2F)\cap\mathbb N_{>0}$, where $2F=F+F$ permits repetitions. For some $B'\subset B$,
$$F\ \cup\ (3T+1+B')\quad\hbox{is }B_3,\qquad
|B'|\ge\frac{n}{1+2|D_1|+2|D_2|}.$$
The coordinates of the entire first block are prescribed exactly. The combined set is contained in $[0,4T+1]$, even when the two input diameters are comparable.

## A graph constructed from actual mixed collisions

For $d\in D_2$, put an edge on every pair of vertices of $B$ at distance $d$. These edges contribute at most $2|D_2|$ to each vertex degree. For $d\in D_1$, consider comparisons
$$x_1+x_2-y_1-y_2=d,\qquad x_1\le x_2,\quad y_1\le y_2,$$
whose positive and negative multisets have disjoint supports. Join $x_1$ to $y_1$. For a fixed $d$ and fixed $x_1$, at most one such comparison exists. Indeed equality of two expressions $x_2-y_1-y_2$ gives
$$x_2+y'_1+y'_2=x'_2+y_1+y_2.$$
The $B_3$ property identifies the multisets, and $x_2$ differs from both $y_1,y_2$. Hence $x_2=x'_2$ and the ordered negative pair also agrees. The argument fixing $y_1$ is identical with the signs reversed. The extra degree is at most $2|D_1|$, even when both positive sites or both negative sites coincide. Process the donor sites in increasing order, accepting each site which has no already accepted neighbour. Every rejected vertex in every prefix has an accepted neighbour in that same prefix. Each accepted vertex accounts for at most one plus its degree many sites. Thus the retained fraction holds in **every donor prefix simultaneously**.

In the union, the physical sum of a triple containing $k$ sites of the second block lies in $k(3T+1)+[0,3T]$. Thus an equality uses the same $k$ on both sides. The cases $k=0,3$ follow within the corresponding block. With $k=1$, a different second-block site would make an edge of difference in $D_2$. When the second-block sites agree, their removal leaves two equal pair sums of $F$. With $k=2$, different first-block sites require a positive pair-sum difference in $D_1$ in the other block. If its two representations are disjoint, their least opposite vertices make an edge. If they share a site, cancellation gives an edge of distance in $D_1\subset D_2$. Equal first-block sites leave uniqueness of pairs in $B$. Every collision is therefore trivial.

## Improved retention for growing seeds

One can also obtain
$$|B'|\ge \frac{\max(0,n-|D_2|-|D_1|)}{2\sqrt{2\max(1,|D_1|)}}.$$
Every fixed positive pair difference occurs at most once in $B$ by the $B_2$ property. Delete one endpoint for each $d\in D_2$ which occurs as a difference. For each $d\in D_1$ remove one endpoint if $d$ occurs as $2(x-y)$; here too there is at most one pair for each $d$. The surviving set has size $N\ge n-|D_2|-|D_1|$. Each remaining disjoint comparison has at least three distinct vertices. There are at most $N|D_1|$ comparisons by the fixed-$x_1$ argument. Retain vertices independently with probability $p=1/\sqrt{2\max(1,|D_1|)}$. The expected number retained minus the number of surviving comparison supports is at least $pN-p^3N|D_1|\ge pN/2$. Removing one site per surviving support gives the result. In particular the retained proportion is of order $1/m$ when the donor set is much larger than $m^4$.

The proof is elementary and concerns finite third-order sets. Its application to exceptional cubic shifts is given in [SharpCubicShiftHeight.md](SharpCubicShiftHeight.md).

## Retention in every donor rank interval

Put $\Delta=2|D_1|+2|D_2|$ and $s=8(\Delta+1)$. Partition the ordered donor into consecutive full chunks of $s$ sites and a possible final incomplete chunk. There is an independent set containing one site from **every full chunk**. In particular a single $B'$ contains at least $\max(0,\lfloor L/s\rfloor-1)$ sites in every donor interval of $L$ consecutive ranks. This version has no dependence on the donor size.

Choose one uniformly random site from each full chunk, independently between chunks. Edges within one chunk cannot be chosen. An edge between two chunks is chosen with probability $s^{-2}$. An edge event depends only on events sharing one of its two chunks, at most $2s\Delta$ others. The symmetric Lovász local lemma applies since $e(2s\Delta+1)/s^2<1$, giving an outcome with no chosen edge. Every length-$L$ interval contains at least $\lfloor L/s\rfloor-1$ entire chunks.

## Finite grafts in every order

For arbitrary $h\ge2$, let $F,B\subset[0,T]$ both be $B_h$. Let $D$ be the set of positive differences in $(h-1)F-(h-1)F$. If $D$ is empty, a single seed site gives no same-count obstruction. Otherwise choose $\alpha\in\mathbb R/\mathbb Z$ such that $\|d\alpha\|\ge1/(4|D|)$ for every $d\in D$. Such $\alpha$ exist because the forbidden arcs for each nonzero $d$ have total measure $1/(2|D|)$ under the measure-preserving map $\alpha\mapsto d\alpha$. Divide the circle into $8h|D|$ equal half-open bins. Some bin contains at least $|B|/(8h|D|)$ of the values $\alpha b$, counted with multiplicity, giving a donor subset $B'$.

In $F\cup(hT+1+B')$ equal physical $h$-sums use equal numbers $k$ of donor sites. A nonzero difference of the two old subsums with $0<k<h$ belongs to $\pm D$, by padding the shorter equal-length sums with the same seed site on both sides until each has $h-1$ terms. The difference of donor phase sums has circle distance at most $k/(8h|D|)<1/(4|D|)$, so this difference cannot match the old one. Equal old subsums and equal donor subsums recover both multisets by lower-order uniqueness within each block. This gives the same-scale graft in every order while keeping the old coordinates and translating every retained donor by the same integer.
