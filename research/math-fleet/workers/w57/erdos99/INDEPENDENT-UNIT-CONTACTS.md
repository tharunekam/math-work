# Independent contact additions and congruence of embedded unit graphs

Let $A$ be a triangle-free global diameter minimizer with minimum separation one and diameter $D$. Suppose there are $f_3$ isolated sites whose nearest-neighbor distance is at most three. Take this input as given. The following conclusions use the original plane positions and apply even if the original unit-contact graph is disconnected.

Choose a maximal set $P$ of these sites with pairwise distances strictly above six, and put $s=|P|$. Every candidate lies in some closed disk of radius six about $P$. Each such disk contains at most 169 sites of $A$, since the open disks of radius one half around them are disjoint and lie inside the disk of radius $13/2$. Thus $169s\ge f_3$.

For each $p_i\in P$, choose an old nearest neighbor $q_i$, write $d_i=|p_i-q_i|\in(1,3]$, and let $x_i=q_i+(p_i-q_i)/d_i$. These anchors are all distinct and none belongs to $P$. Move any chosen combination of the $p_i$ independently along their segments to $x_i$, each with its own parameter in $[0,1]$. Every position remains in the original convex hull, whose diameter is $D$. Two moving sites stay at distance greater than $6-2-2=2$. Against stationary sites, before the endpoint the triangle inequality gives the strict lower bound $d_i-t(d_i-1)>1$ for $0\le t<1$. At the endpoint only $q_i$ is at distance one. Indeed, with $\lambda=1/d_i$,

$$
 |x_i-r|^2-|x_i-q_i|^2
   =\lambda(|p_i-r|^2-|p_i-q_i|^2)+(1-\lambda)|q_i-r|^2>0
$$

for every other stationary site $r\ne q_i$. Every old unit pair remains in place. Hence all states have the original cardinality, exact minimum distance one, and by global minimality exactly the original diameter. They stay triangle-free. Precisely the sites whose time parameter is one add their new edge. The disjoint disks of radius two around the $p_i$ identify the moving labels in the unlabeled point set, so this parameterization of the cube is injective.

## Distinct geometric contact graphs at one fixed contact count

Write $m$ for the original number of unordered unit edges. For each subset $J$ take the binary state whose moved sites are exactly those indexed by $J$. Its geometric unit-edge set is $E_0\cup\{x_iq_i:i\in J\}$. Distinct subsets give distinct sets of segments even after discarding all isolated vertices.

Fix one old unit edge $ab$. Every plane isometry taking any one of these segment sets to another must take $ab$ to a member of the common pool of $m+s$ geometric segments. Each target segment admits two choices for the ordered images of $(a,b)$, and each ordered choice determines at most two isometries, including reflections. An isometry sends a given geometric edge set to at most one other binary state. Therefore at each fixed $0\le j\le s$, at least

$$
 \frac{\binom{s}{j}}{4(m+s)}
$$

of the geometric unit-edge sets with exactly $m+j$ edges are pairwise incongruent. In the middle slice $\binom{s}{\lfloor s/2\rfloor}\ge 2^s/(s+1)$. The unit-edge graph is planar, since two unit segments with distinct endpoints cannot cross in a unit-separated set. Thus $m=O(|A|)$. Whenever $f_3$ has a positive linear lower bound in $D$ and $|A|=O(D^2)$, this gives exponentially many distinct embedded contact graphs at a single contact count.

At the state with all $s$ slides completed, each new point $x_i$ can also rotate independently over a small open arc of the unit circle about $q_i$. To see the upper slack, $x_i$ is a strict convex combination of distinct $p_i$ and $q_i$. The strict convexity of the Euclidean closed disk implies that $x_i$ is strictly inside the radius-$D$ disk about every stationary site. For two moving endpoints, $|x_i-x_j|<D$ also follows by applying this argument first with the original $p_j$ and $q_j$, then taking their convex combination. There is strict lower slack away from the sole contact $x_iq_i$. Finiteness allows common sufficiently short arcs, all disjoint from each other and from the other stationary sites. The resulting $s$ angular parameters vary the embedded unit graph itself and retain exactly the same abstract graph. Forgetting plane isometries has finite fibers: two fixed contact anchors have only finitely many preimages among the vertices of any fixed reference graph. In particular this family of embedded unit graphs has semialgebraic dimension at least $s$ modulo congruence.

## Scope for the triangle problem

Independent additions to originally isolated sites need not create new cycles. In the regular odd shell construction, all interior sites start isolated. Interior sites sufficiently far from the shell may be chosen in disjoint widely separated neighbor pairs. For example, select disjoint pairs of adjacent lattice sites of spacing slightly above one in the disk and take one site of each pair as the mover. They can be included among the retained sites, since choosing any fixed positive density of disjoint such pairs uses fewer than the available sites. The abstract graph on each slice consists of the original cycle, $j$ independent edges, and the remaining isolated vertices. All subsets of size $j$ then give isomorphic abstract graphs. This packing is a local, nonglobal minimizer. It rules out deriving a triangle from independence and the contact graphs alone. For the actual global problem, ruling out large families of embedded *unit-edge sets* would suffice; many degrees of freedom belonging only to isolated points would not affect that condition. [Regular odd shell construction](FREE-SITE-EXCHANGES.md)
