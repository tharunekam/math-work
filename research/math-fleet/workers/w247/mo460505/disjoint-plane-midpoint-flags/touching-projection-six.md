# Every center has an exterior plane pair sharing at least six projected directions

Suppose the 133-point Steiner triple system exists in which every noncollinear triple generates a 13-point plane. Fix a point $z$. An exterior plane omits $z$, and its support consists of the 13 distinct lines through $z$ on which its points lie. Count unordered pairs of distinct exterior planes $P,Q$ meeting in a physical line and sharing at least six support directions.

* Every $z$ has at least **158** such pairs.
* The whole system has at least **65,835** such pairs counted with their centers.
* If all 1,463 planes are cyclic STS(13)s, every $z$ has at least **3,361** such pairs.

Thus no system can realize a model in which every distinct exterior-plane pair has at most five common directions. The [signed harmonic and opposite-mitre tables](mitre-intersection-conservation.md) illustrate exactly which weaker conditions permit that artificial cutoff. Existence with larger intersections remains open.

## Pairs of touching doubles are wedges in a ten-point cubic graph

A ray is a physical line through $z$. In any plane $R$ through $z$, consider two physical lines missing $z$, on the same three rays, which intersect at $p$. Call this unordered pair a touching double. Its common point $p$ is fixed; its endpoints on the other two rays are exchanged. For a ray $e$, let $u_{Re}$ count the touching doubles of $R$ in which $e$ is switched, and put $u_e=\sum_Ru_{Re}$.

Take two touching doubles from different hosts sharing the switched ray $e=zab$. Write $p,q$ for their fixed points. The two host planes already contain $e$ and cannot share another point, so $p,q$ are distinct and off $e$. The two marked lines through $a$ span $P$; those through $b$ span $Q$. If $P$ contained $z$, it would coincide with each host by its marked line through $a$. If $P=Q$, it would contain both lines of the first double and hence its whole host, contrary to the previous conclusion. Thus these are distinct exterior planes containing $p,q$. Their intersection is the complete physical line $L=pq$. Three distinct switched rays are visible: $e$ and the other switched ray from each double. Hence at least six common directions are visible, including the three fixed directions of $L$.

For fixed $P,Q$, let $S\subset P\setminus L$ be the matched points: $x\in S$ exactly when the third point $f(x)$ of $zx$ is in $Q$. Then $k=|S|$ and their total support intersection is $s=3+k$. Make the graph on the ten points of $P\setminus L$ whose edges $xx'$ have their third point $p$ on $L$. The three points of $L$ give three disjoint matchings, so the graph is cubic. Every edge of the graph induced on $S$ corresponds to a touching double: the plane on $z,x,x'$ contains $p,f(x),f(x')$ and intersects $Q$ in the line $p,f(x),f(x')$. For two incident edges at $a$, their fixed points are distinct and their host planes distinct. Indeed, if a single host contained both touching doubles, it would contain their two lines through $a$ and would equal $P$. This recovers the initial pair of touching doubles from each unordered pair of adjacent edges. Conversely their two other switched rays lie outside $L$ and give the two neighbors of $a$. The identification gives the same touching doubles on interchanging $P,Q$. Distinct hosts share only one ray, so no pair of doubles is counted twice.

Writing $d_S(x)$ for the degree of $x$ in this induced graph gives the exact count
$$
W_z=\sum_e\binom{u_e}{2}-\sum_{R,e}\binom{u_{Re}}{2}
=\sum_{\{P,Q\}:\ |P\cap Q|=3}\ \sum_{x\in S}\binom{d_S(x)}{2}.
$$

## Lower bounds from the rooted plane tables

For one root in one plane let $i$ be the number of touching doubles and $w=\sum_e\binom{u_{Re}}2$. Enumeration of the 13 roots of each model gives the following multiplicities.

| Plane type | $(i,w)$ with number of roots |
|---|---|
| cyclic | $(6,9)$ at 13 roots |
| noncyclic | $(3,1)$ at 3 roots, $(3,3)$ at 1, $(4,2)$ at 6, $(4,4)$ at 3 |

Let $\Phi(v,b)$ denote the minimum of $\sum_{j=1}^b\binom{a_j}{2}$ over nonnegative integers with $\sum a_j=v$. For $v=qb+r$, this is $(b-r)\binom q2+r\binom{q+1}{2}$. A root lies on 143 planes and has 66 rays. If $t$ touching doubles occur there, $429\le t\le858$, each touches two switched rays, and the table gives $w\le2i-3$. Consequently
$$
W_z\ \ge\ \Phi(2t,66)-2t+429\ \ge\ 4719.
$$
In the all-cyclic geometry, $t=858$ and the subtracted term is exactly $143\cdot9$, giving $W_z\ge20163$.

If $n$ planes are noncyclic, the sum of touching doubles over all centers and planes is $78(1463-n)+48n$. Summing the binomial correction gives $117(1463-n)+30n$. Pooling all $133\cdot66=8778$ bins yields
$$
\sum_zW_z\ \ge\ F(n)=\Phi(2(78\cdot1463-30n),8778)-117(1463-n)-30n .
$$
At the endpoints $F(0)=2681679$ and $F(1463)=1009470$.

## How many plane pairs can carry these wedges?

The full ten-point cubic carries 30 wedges, which already gives $\lceil4719/30\rceil=158$ pairs at every center. Their number of common directions is at least six by the bijection. For subsets of sizes $3,4,5,6$, the checked maximum wedge counts are $3,5,7,10$ in each of the two plane models. The [support-separation theorem](../projected-direction-supports/README.md) shows that distinct supports intersect in at most nine rays; equal supports here have $k=10$. Its global bound for doubled supports gives $N_{10}\le12n$, where $N_{10}$ counts our $k=10$ cells over all centers. If $N$ counts all our cells with $s\ge6$, it follows that
$$
10N+20N_{10}\ \ge\ \sum_zW_z,\qquad
N\ \ge\ \left\lceil\frac{F(n)-240n}{10}\right\rceil\ \ge\ 65835.
$$
The last expression is smallest at $n=1463$; the checker evaluates all 1,464 integers.

In the all-cyclic case no opposite rooted mitre can occur. For these shared-line cells the [secant correspondence and cap enumeration](shared-line-perspectivities.md) imply $k\le5$. The 150 possible zero-mitre maps at $k=5$ give precisely 12 with one wedge, 54 with three, and 84 with six. For $k\le4$ the unrestricted bound is five. Thus every counted plane pair contributes at most six wedges, giving $\lceil20163/6\rceil=3361$.

The [finite checker](touching-projection-six.cjs) enumerates pairs of lines at every root of both explicit STS(13) tables, all subsets of the ten-point graphs and all 150 candidates in the previously verified five-match list. Its [output](touching-projection-six.json) records the exact arithmetic used here.
