# Independent audit of the growing-core construction

**Verdict.** For every integer $t\ge2$, with $c=4^t$ and $n=5c+t+1$, the constructed graph is square-free, has exactly half the cube’s edges and is a strict local optimum of $(|E|,-D)$ under arbitrary single-star replacements. Its normalized signed face count is
$$
\frac{D}{2^n}=\frac{c^{3/2}-c-\sqrt c}{4}.
$$
Consequently $D/(n2^n)\sim\sqrt c/20$ and tends to infinity. The strict-above-half variant also has an unbounded ratio. These are obstructions to the proposed local bound. The asymptotic extremal edge-density problem remains open. [Construction audited](../erdos86-density-star/no-uniform-linear-defect.md) · [Previously audited finite matching and four-clique construction](../erdos86-density-star-independent/review.md)

## The core and the two matchings

An undirected sign of an edge in outer base direction $i$ has the same value at outer parity vectors $u$ and $u\oplus e_i$. Thus its multiplier in the recursive product is constant as the entire $i$th block varies with all other blocks fixed. This proves agreement at each new edge’s endpoints. A face in one block has its four outer multipliers equal and inherits its inner product $-1$. Across blocks, each inner edge sign occurs twice and the product reduces to the outer square product $-1$. With constant inner sign sum $h$, the product sign sum at each new vertex is $h\sum_i f_i(u)=2h$. The Q4 input has sign sum 2, so at dimension $c$ it is $\sqrt c$ and the degree is $r=(c+\sqrt c)/2$. Each square retains one or three edges.

A replacement is feasible exactly when its chosen directions contain no two for which both opposite edges of their square are retained. At a center of a signed core, orient $i\to j$ when the sign in direction $j$ is unchanged upon flipping $i$. The $-1$ square product makes exactly one orientation hold. If $i$ is currently negative and $j$ is positive, the arc $i\to j$ is exactly the conflict between them. Equal-sign directions cannot conflict, since two positive opposite edges would force opposite signs at the center. A directed matching from every negative to distinct positives therefore caps every feasible star at the number of current positives.

For the Q4 input, the one missing direction beats every positive direction. At the neighbor along a positive direction $i$, both the returning $i$-edge and the edge in the missing direction are present. The matching removes one of the other two edges there. Hence $i$ has exactly one outgoing arc among its two positive peers, proving those three form a directed cycle. The square-unique-missing-edge and matching facts for this fixed 16-vertex input were checked independently in the earlier audit.

Within a recursive block, the tournament is the inner tournament, since the two outer signs cancel. Across two blocks its orientation is constant between all their vertices and equals the corresponding outer arc. Three blocks preserve the signs and form a directed triangle. The fourth beats them all and reverses its inner signs.

Assume an inner vertex has $P$ positives and $M$ negatives, $h=P-M>0$. The induction maintains a matching of size $M$ on negative-to-positive arcs and a matching of size at least $\max(0,M-h)$ on positive-to-negative arcs. These are two separate matchings. In the base $P=3,M=1,h=2$ the forward matching has size one and the reverse requirement allows size zero.

- **Forward step.** In each triangle block match its $M$ negatives to $M$ positives in the next block. These three sets of pairs are endpoint-disjoint, since the signs used at each receiving and departing end differ. There remain exactly $3h$ unused triangle positives. In the reversed block an inner reverse matching of size $k\ge\max(0,M-h)$ becomes a forward matching. It leaves $P-k\le2h$ new negatives. If $M<h$, even the empty inner matching leaves just $P=M+h<2h$. Each remaining reversed-block negative has an arc to every unused triangle positive, giving distinct partners for all.
- **Reverse step.** In the reversed block the inner full forward matching now goes from positives to negatives, covering $M$ of its $P$ new negatives. Each triangle block sends $M$ positives to the $M$ negatives in the next block. Every triangle negative is covered, and the only $h$ uncovered negatives belong to the reversed block. The new sign sum is $2h$, so this exceeds the required reverse-matching guarantee.

The argument applies independently at each vertex, whose four inner tournaments may differ. Only their common counts and matching guarantees are used. No enumeration at higher levels is needed.

## Feasible replacements in every facet

Put $g=c\ge16$, let $x$ have $4g$ coordinates, $z$ have the $c$ core coordinates, and $y$ have $m$ outer coordinates. In the sparse facet the previously audited translates of offsets $0,1,4,6$ partition the normalized $x$-directions into $g$ disjoint four-cliques. Their signed differences $\pm1,\ldots,\pm6$ stay distinct modulo $g$. The extra conflicts for uncovered group pairs join two normalized label-1 directions. Thus the current zero labels are feasible and the $x$-capacity is exactly $g$. A $z$-flip changes every selected sibling label, preventing a full mixed square. The separate $x$- and $z$-caps are simultaneously attained, so the sparse horizontal degree and star cap are both $g+r$.

In a dense facet, write $A$ for the current $x$-set. Any two missing $x$-directions conflict because each status flips along the other coordinate. Each missing $x$ also conflicts with every retained $z$ because a $z$-flip makes that $x$ present, while an $x$-flip leaves the core unchanged. A star introducing a missing $x$ has size at most $|A|+1+c-r$ horizontally. This is strictly below the current $|A|+r$, since $2r-c=\sqrt c\ge4$. Without a new $x$, tying requires all $A$ and a maximum core star. Every dense $xx$ square has one edge in each direction, and every $xz$ square has exactly one $x$-edge. Neither can be full, empty or opposite-only.

Every $y$-direction uses the parity excluding itself. Squares involving $y$ have exactly one edge in at least one direction, so remain square-free and contribute zero to $D$. At a center let $Y$ denote the current outer set. The missing $y$-directions form a clique. Adding one excludes all $r$ core directions present at its neighbor, since a core flip makes that missing outer edge present. At most $c-r$ core directions remain available. In the sparse facet the horizontal loss is at least $2r-c$; in a dense facet it is at least $2r-c-1$, even allowing one missing $x$. A single new outer edge cannot offset either loss.

Without any new outer edge the horizontal cap forces every outer edge to stay in a tie. At a sparse center **all** horizontal neighbors have common total degree $g+r+(m-|Y|)$. At a dense center the only horizontal edges that can change in a tie are core edges. Every one of the $c$ candidate core neighbors has the same total degree
$$
r+(4g-|A|)+(m-|Y|),
$$
since each core flip reverses the entire checkerboard $x$-set and the entire outer set. This equality includes neighbors originally attached to the center and those originally detached. Exchanging $b>0$ edges at a tie leaves the center degree unchanged. If $d$ is the common affected-neighbor degree before the change, the $b$ gains add $bd$ and the $b$ losses subtract $b(d-1)$ from the sum of degree binomials. Consequently the face identity increases $D$ by exactly $b$. This establishes strictness for every genuinely different feasible star.

## Independent global count

For a uniform vertex of any square-free $Q_n$ subgraph with degree $d$, summing $1-\#\text{edges}+\#\text{adjacent edge pairs}$ over faces gives
$$
D/2^n=\tfrac12\mathbb E[(d-n/2)^2]-n/8.
$$
This provides a second way to normalize the full construction. Let $s=\sqrt c/2$, let $f=2^{-m}$ be the sparse fraction, and let $w$ be the weight of $y$. Relative to $(4g+c)/2$ the sparse horizontal degree is the constant $s-g$. The dense horizontal degree has mean excess $s$ and variance $g$. Indeed, conditional on the parity of $(x,z)$, the vector $x$ remains uniform since $z$ has at least one free bit. According to that parity the dense $x$-degree is either the weight of $x$ or its complement, both binomial with parameters $4g,1/2$.

At each fixed $y$ the outer degree is $w$ or $m-w$, equiprobably depending on the parity of $(x,z)$. The conditional mean dense horizontal excess is $s$ for either parity. The horizontal and outer centered cross term is therefore zero, also in the constant-degree sparse facet. Averaging $(w-m/2)^2$ over all $y$ gives $m/4$. Hence
$$
\mathbb E[d-n/2]=s-fg,\qquad
\mathbb E[(d-n/2)^2]=(1-f)(s^2+g)+f(s-g)^2+m/4.
$$
Using $s^2=c/4$ and $n=4g+c+m$ gives $D/2^n=f(g^2-2sg-g)/2$. For $g=c=4^t$ and $m=t+1$, one has $f=s/g$, giving the claimed exact mean and defect. For $m=t+2$ the mean excess becomes $s/2>0$ and the normalized defect halves, with the same strict star argument and divergent ratio.

This audit uses the previously checked finite Q4 input and proves the recursion for every level. The author’s C++ check on the first two core levels is supplementary. The growing-dimension theorem has no formal Lean verification in this audit.
