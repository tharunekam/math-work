# A neighborhood excluded by the registered paired-half hypothesis

In the registered Vega16 statement, each extreme half is represented by a filled set and a single pivot. The complementary-half hypothesis requires every such pair of complementary halves to have combined ordered energy strictly above $2/25$. This note proves a stronger density condition for any weight meeting that hypothesis.

Let $u=(2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4)$ and $p=u/30$. Suppose $w\ge0$, $\sum w=1$, and every independent set has mass at most $2/5$. Then

$$Q(w)\le\frac{37}{150}+\frac1{336000}
\quad\Longrightarrow\quad
\text{some extreme half }h\text{ has }Q(h)+Q(w-h)<\frac2{25}.$$

The conclusion also holds throughout the total-variation neighborhood of radius $1/25$ around an explicit segment. For this neighborhood statement, normalization and nonnegativity suffice.

## The one-dimensional face

The minimal face of the closed independence polytope that contains $p$ consists of the points $(u+s d)/30$ for $-1\le s\le2$, where

$$d=(-1,0,-1,-1,0,-1,0,0,0,0,1,0,0,1,1,1).$$

Four coordinate inequalities and sixteen maximal independent-set inequalities are tight at $p$. The span of these equalities together with the mass equation has rank fifteen, and $d$ annihilates them. Intersection of their line with the original inequalities gives the two stated endpoints. The accompanying integer check reconstructs all 443 independent sets and checks the rank, the direction and both endpoints. On the segment $Q((u+s d)/30)=(222+12s^2)/900$.

Take $S=\{3,4,5,6,13,14\}$. Its mass is always $1/2$ on the segment. Only the edges $\{3,6\}$ and $\{6,13\}$ can carry weight within $S$; the complement has only $\{2,7\}$ and $\{7,10\}$. The two ordered energies are each $18/900=1/50$, for every $s$.

All entries of the registered graph agree on positive coordinates with the mixed cut already used in W160’s two-weight work. The reference capacities here vary along the face of the density minimizer.

## Moving complementary halves

The following simultaneous transfer and its quadratic correction were already established in W160’s [CutTransport.lean](https://github.com/tharunekam/math-work/blob/960e5345d8fdb1bd7d7ca50cd8c80d73c1876caa/research/math-fleet/workers/w160/vega16/two_weight/CutTransport.lean). Consider any normalized weight $v$ and two complementary halves $h_1,h_2$. Let $w$ be another normalized weight and $D=\frac12\|v-w\|_1$. At each vertex retain the common mass $\min(v_i,w_i)$, split between the two halves in their original proportions when $v_i>0$. Write the deficits of the resulting halves as $d_1,d_2$. Their sum is $D$. Refill each with the fraction $d_j/D$ of the new surplus at each vertex, omitting this operation if $D=0$.

The retained part of half $j$ has mass $1/2-d_j$, and the added part has mass $d_j$. Its energy increase above the original half is at most $2(1/2-d_j)d_j+d_j^2=d_j-d_j^2$. Thus the combined increase is at most $D-D^2/2$. Starting from the face, any $D\le1/25$ gives combined energy strictly below $2/25$.

At $p$ we use a second pair. In integer units take
$X=(0,3,2,2,3,0,0,0,0,0,1,0,0,0,0,4)$ and $Y=u-X$. Both have mass 15. Their combined ordered energy numerator is 38. Every vertex has neighbor mass at most 10 in each half, in the same integer units. For a transported half the retained part is bounded entrywise by the initial half, so the energy of the cross term with the added part is at most $(2/3)d_j$. The combined ordered energy is at most $38/900+(2/3)D+D^2$. At $D=1/20$ this bound is $281/3600<2/25$. It holds throughout the ball of that radius.

By the independently checked stability estimate, $\|w-p\|_2^2\le210(Q(w)-37/150)$. In dimension sixteen, total variation is at most $2\|w-p\|_2$. The displayed energy threshold therefore places $w$ in the radius-$1/20$ ball.

Triangle-freeness gives a further bound throughout the admissible independence domain. The total mass of every vertex neighborhood at the target $w$ is at most $2/5$. If $f_j$ is the retained part and $h_j$ the refilled part, symmetry gives $Q(h_j)-Q(f_j)=B(h_j-f_j,h_j+f_j)$. Both $h_j$ and $f_j$ are bounded by $w$, so this increase is at most $(4/5)d_j$. The paired increase is at most $4D/5$. Thus the radius $1/20$ applies around the entire segment when the independence bound holds, including points away from its minimizing center. The candidate modules PairTransportTV.lean and DensityFace.lean give the general transport and its concrete registered extreme-half form.

## Rounding to a registered extreme half

This step follows W160’s [PairedRounding.lean](https://github.com/tharunekam/math-work/blob/960e5345d8fdb1bd7d7ca50cd8c80d73c1876caa/research/math-fleet/workers/w160/vega16/two_weight/PairedRounding.lean). Given a feasible fractional half with two partially occupied vertices $i,j$, move mass between them, keeping its total fixed. The resulting combined energy of this half and its complement is quadratic in the amount moved, with quadratic coefficient $-4A_{ij}\le0$. At least one feasible endpoint has combined energy no larger. There one more vertex is empty or full. Iteration leaves at most one partially occupied vertex, giving exactly the registered filled-set and pivot representation. If there is no partial vertex, any positive unfilled vertex may serve as the zero residual pivot.

This proves the asserted exclusion for the registered paired-half hypothesis. The certificate for the sharp density estimate and its stability estimate are in the same directory.
