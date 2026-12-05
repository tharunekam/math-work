# Weak triple packing when doubling is injective

Let $A$ be a finite subset of an abelian group in which $2x=2y$ implies $x=y$. Assume there is no equality of two triple sums involving six distinct elements of $A$. Write $n=|A|$ and $S$ for the sums of three distinct elements. Then
\[
                    \binom n3\ \le\ 3|S|+2n^2 .
\]
Thus $A\subset[1,N]$ implies $n\le(54N)^{1/3}+15$. In a finite odd-order group of cardinality $Q$ it gives $n\le(18Q)^{1/3}+15$. This refines the arbitrary-group estimate used in [SharpPhaseDefectEntropy.md](SharpPhaseDefectEntropy.md) for rounded phase groups of odd order. The six-distinct condition is often denoted $B_3^*$. See [C. Timmons, *Upper and lower bounds on $B_k^+$-sets*](https://arxiv.org/abs/1306.4941) for the definition and prior finite interval estimates.

## Disjointness of four-fold pair classes

For a pair sum $s$, its unordered pairs of distinct vertices form a matching. If two different pair sums $s,t$ are each represented at least four times, their vertex supports are disjoint. Suppose otherwise: write $s=x+b$ and $t=x+c$ with $b\ne c$. In each class keep just the pairs avoiding both $b,c$; at least two disjoint pairs survive in each. If any retained $s$ pair $P$ is disjoint from a retained $t$ pair $Q$, then $\sum P+c=\sum Q+b$ is forbidden. Thus every pair on either side meets every pair on the other side. As pairs have size two and each side is a matching, both sides have exactly two pairs. The two unions of these pairs are the same set of four vertices: each of the two $s$ pairs contains one vertex from each of the two $t$ pairs. Summing this set in the two ways gives $2s=2t$, a contradiction. Hence
\[
                \sum_{s:r(s)\ge4}r(s)\le n/2,\qquad
                \#\{s:r(s)\ge4\}\le n/8 .
\]

## Classification of multiplicity four

At a fixed triple sum $t$, distinct three-element representing sets meet in exactly one vertex: disjointness is forbidden, and sharing two would identify the third. A family without a common center has maximum degree at most three, since an edge avoiding a given vertex must meet every edge through it in different positions.

If some vertex $a$ has degree three, write the three edges through it as $a$ plus three disjoint pairs of common sum $s=t-a$. Every edge avoiding $a$ is a transversal choosing one member of each pair. Two different such transversals would meet in exactly one vertex, so they flip the choices in the other two pairs. If the first transversal chose $u,v$ in those pairs, equal transversal sums imply
\[
               u+v=(s-u)+(s-v),\qquad 2(u+v)=2s .
\]
Injective doubling forces $u+v=s$, making $v$ the partner of $u$ in the same pair despite their belonging to different disjoint pairs. Therefore there is at most one transversal.

If every vertex has degree at most two, each edge meets at most three other edges, so the family has at most four. Four such edges would have six pairwise intersections, all distinct by the degree bound; they fill all twelve vertex incidences. Label the intersection of edges $i,j$ by $x_{ij}$. Sum edges 1 and 2 and subtract edges 3 and 4. Equal edge sums give $2x_{12}=2x_{34}$, contradicting distinctness. Thus in this case at most three edges occur.

It follows that every centerless family of four has exactly three spokes through a single vertex $a$ and one transversal, and every family with at least five edges has a center. The four-edge configuration occurs already for the integer weak set $\{0,5,12,17,33,38,45\}$ at sum 50, with its three spokes through zero and transversal $\{5,12,33\}$.

## Counting the excess over three

All centered families of multiplicity at least four together have at most $n\sum_{s:r(s)\ge4}r(s)\le n^2/2$ triples. A centerless four-edge family contributes only one excess above three. For its spoke pair sum $s$, if $r(s)\ge4$ then at most $n(n/8)$ such triple-sum values can arise, by choosing $a$ and $s$. Otherwise $r(s)=3$. The three pairs are fixed by $s$ and their transversal has at most eight possible choices. Its sum determines the original triple sum $t$, so these cases give at most $8\binom n2/3$ further sum values. Adding the three errors gives at most $(1/2+1/8+4/3)n^2<2n^2$, as claimed.

In the interval case $|S|\le3N$, hence $n^3-15n^2+2n\le54N$. If $n\ge15$ then $(n-15)^3\le n^2(n-15)\le54N$; the smaller cases are immediate. Replace $3N$ by $Q$ for finite odd-order groups. These are finite packing bounds for the six-distinct relaxation.
