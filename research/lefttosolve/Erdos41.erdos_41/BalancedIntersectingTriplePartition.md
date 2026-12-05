# A balanced partition of an intersecting-triple set into two ordinary B₃ sets

Let $A$ be a finite or infinite subset of the integers. Assume that any two equal triple sums in $A$ have a value in common, including triples with repeated entries. This is the $B_3^+$ condition. For any prescribed enumeration $a_1,a_2,\ldots$ of $A$, there is a partition into ordinary $B_3$ sets $A_0,A_1$ such that each of the pairs $(a_1,a_2),(a_3,a_4),\ldots$ is split between the two classes. In particular each class has either $\lfloor n/2\rfloor$ or $\lceil n/2\rceil$ of the first $n$ vertices simultaneously for every $n$. With the natural enumeration in $\mathbb N$, the result transfers positive lower cubic growth with sharp asymptotic factor $1/2$.

The proof classifies all nontrivial pair-sum identities. A pair always denotes an unordered multiset of size two. Distinct pairs of the same sum have disjoint supports by cancellation. A **relation** is an equality between two such distinct pairs. Fix $x\in A$. Write a relation through $x$ as a row
\[
                 x+w=u+v,\qquad \{x,w\}\cap\{u,v\}=\varnothing .
\]
The sums $x+w$ are called columns at $x$. Positive pairs $\{u,v\}$ from different columns of $x$ must intersect: given another row $x+w'=u'+v'$, compare $u+v+w'=u'+v'+w$. Disjointness inside each row and $w\ne w'$ leave only a common positive vertex.

## Isolated pair-sum classes

Call a sum class special if it has at least three distinct representations, or if it has at least two including a diagonal. Every relation touching the union of its representation supports belongs to this same sum class.

First consider a diagonal class $s=2t$ with an alternative pair $t-h,t+h$ for some $h\ne0$. Its only directed $h$-edges in the entire set are $(t-h,t)$ and $(t,t+h)$. Indeed if $z,z+h\in A$, compare
\[
                  (t+h)+z+z=(t-h)+(z+h)+(z+h).
\]
Intersection forces $z=t-h$ or $z=t$. This argument works with either sign of $h$.

At an endpoint $x=t-h$ of the progression the row with partner $t+h$ has positive pair $\{t,t\}$. A row in any other column must therefore contain positive vertex $t$. Write it $x+w=t+v$, so $w-v=h$. The two allowed edges give either $v=x$, contradicting row disjointness, or $w=t+h$, the original column. The same holds at the other endpoint. At the center $x=t$, any competing column must intersect the positive pair $\{t-h,t+h\}$. For example if the positive vertex is $t+h$, then $x+w=(t+h)+v$ again gives $w-v=h$. Here the options give $w=t$ or $v=t$, contrary respectively to the different column or disjointness. The other sign is identical. This accounts for every endpoint in every representation of $2t$.

Now consider a class of sum $s$ with at least three disjoint ordinary pairs, and no diagonal. If $x$ is in the class, its partner is $s-x$. Choose two different other pairs $\{a,a'\},\{b,b'\}$. Any row at $x$ with another partner $w$ must meet both. After exchanging labels in the two pairs it has $x+w=a+b$. Now
\[
                 2a+a'=x+b'+w,\qquad 2b+b'=x+a'+w .
\]
The first equality forces $w\in\{a,a'\}$ and the second $w\in\{b,b'\}$, an impossibility. Therefore a special class is isolated. Different special classes have disjoint vertex sets. Match the two vertices of every nondiagonal representation in each special class. Every one of its relations contains a matched pair; a sum class has at most one diagonal in the integers.

## Isolated equal-gap components

Remove the vertices of the special classes. Their isolation means that this removes only their relations. In the remaining set $D$, all relations use four distinct vertices and each pair sum has at most two representations. At any vertex $x$ there is therefore at most one positive pair per column. The positive pairs at $x$ are distinct two-element sets and are pairwise intersecting. Any such family has a common vertex or consists of the three sides of a triangle: once $\{a,b\},\{a,c\}$ are fixed, any pair avoiding $a$ must be $\{b,c\}$, which also precludes any fourth distinct pair.

A triangle cannot occur. Put $w_{ij}=i+j-x$ for its three pairs. The three partners are distinct, differ from $x$, and $a,b,c$ are all distinct from $x$. The equality
\[
                   a+a+w_{bc}=x+w_{ab}+w_{ac}
\]
has disjoint supports: $a=w_{ab}$ or $a=w_{ac}$ would force $b=x$ or $c=x$; $w_{bc}=x$ would be a diagonal column, and the other two partners differ from $w_{bc}$. This contradicts $B_3^+$. In particular, when at least two relations go through $x$, all use the same opposite vertex $y$, uniquely determined by any two of their positive pairs.

For $h>0$ consider the directed edges $z\to z+h$ in $D$. They form a matching, since any two incident ones would give a three-term progression and hence a diagonal class. If there are at least three such edges, at each endpoint $x$ any two other edges give two relations at $x$ with common opposite vertex its matched partner $y$. The preceding paragraph says that *every* relation through $x$ uses $y$ opposite it. It thus consists of that edge and one other edge with the same gap, by cancellation. These equal-gap components are isolated and vertex-disjoint for different $h$: a shared endpoint would have two different required opposite vertices, each uniquely determined by the two rectangles supplied by its gap. Match every equal-gap edge in each component.

Every remaining vertex lies in at most one relation. Otherwise two different positive pairs through $x$ share $y$ and have distinct other vertices $z_1,z_2$. Thus $y-x=w_1-z_1=w_2-z_2$, producing three distinct edges of one unsigned gap. The row conditions exclude the source edge from the other two, and the distinct other vertices make those two edges different. This would be a previously isolated equal-gap component. Consequently the remaining relation supports are vertex-disjoint four-point sets. Choose any one matched pair within each. This completes a matching on $A$ with the property that every nontrivial pair-sum relation contains both ends of a matched pair.

## Simultaneous balancing and sharpness

Add the matching formed by consecutive enumeration pairs to this arithmetic matching. Their union is bipartite: the degree is at most two, and every cycle of length at least three alternates the two matchings and has even length. The argument applies to countable infinite graphs too, whose components can be colored by distance parity from their first enumerated vertex. Give the bipartition the colors zero and one. Neither color admits a nontrivial pair relation, because every such relation contains a pair of opposite colors. Equal triples of a single color share a value by $B_3^+$; after canceling that value, uniqueness of the two-term representations gives equality of the original unordered triples. Each color is ordinary $B_3$, and the enumeration matching gives the asserted prefix counts.

The factor is sharp. Let $B=\{10^i:i\ge0\}$ and $A=\{4b,4b+1:b\in B\}$. Base-ten uniqueness makes $B$ ordinary $B_3$. Equal triples of $A$ have identical base multisets and equal numbers of high sheets. If they were disjoint, each pair of aligned occurrences would have complementary sheet bits. The combined number of high bits would be three, inconsistent with its being twice either side's count. Hence $A$ is $B_3^+$. An ordinary $B_3$ subset can contain both endpoints over at most one base, since two full fibers supply a nontrivial pair equality. On the first $m$ complete fibers it has at most $m+1$ elements among $2m$.

This sharpens the prefix loss in [IntersectingTripleRoot.md](IntersectingTripleRoot.md) and gives both halves simultaneously. The $B_3^+$ convention and earlier estimates on intersecting pair-sum classes appear in [Timmons, Upper and lower bounds on $B_k^+$-sets, §3](https://arxiv.org/abs/1306.4941). The argument here is for integer sets. It leaves the unrestricted Erdős 41 question of whether an ordinary $B_3$ set can have positive lower cubic growth open.

The independent enumerable check in [verify_intersecting_matching.js](verify_intersecting_matching.js) tests the whole partition, ordinary $B_3$ on each side, matching coverage, and all prefix counts. With argument 36 it found 139,883 $B_3^+$ subsets of $\{0,\ldots,35\}$ among $2^{36}$ subsets by exact hereditary pruning; largest size seven, 649,732 one-vertex extensions tested. It also checked a 24-point parallel two-sheet construction and a symmetric example with a diagonal class.
