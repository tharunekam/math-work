# Rank-one fitting needs at most one split twin class

For a finite loopless graph let $D$ be the minimum number of unordered pairs on which at least one directed entry of a rank-at-most-one matrix is wrong. Let $R$ be the minimum with the same rank bound and the additional requirement that the matrix be constant on each block of a specified twin-class partition. A class is either a clique or an independent set; adjacency between two classes is constant. The statements hold over every field and allow arbitrary matrix diagonals.

## A structural theorem and an exact finite algorithm

**There is an optimal unrestricted fit whose clique support contains all or none of every class except possibly one independent class.** In particular the exact unrestricted optimum can be calculated in $O(t^2 2^t)$ arithmetic operations from the adjacency template on $t$ classes and their binary-encoded sizes, independently of the number of vertex subsets in the expanded graph.

For a rank-one fit $uv^{\mathsf T}$, take the vertices where both factors are nonzero. Replacing the matrix by the Boolean clique on this support preserves every originally correct pair: a correct edge has both endpoints in the support, and a correct nonedge cannot have both endpoints there. A rank-zero fit is the empty clique. Conversely each clique support gives a rank-at-most-one fit. A nonzero block-constant matrix of rank one has left and right factors constant on the classes, as seen in a fixed nonzero column and row, so $R$ permits exactly the whole-class supports.

Write $n_i$ for class sizes, $x_i$ for selected sizes, $T_{ij}$ for zero/one template entries, and $c_{ij}=1-2T_{ij}$. The cost is

$$
F(x)=|E|+\sum_i c_{ii}\binom{x_i}{2}+\sum_{i<j}c_{ij}x_i x_j.
$$

Choose a minimum-cost support of least cardinality and, subject to both conditions, with the fewest split classes. No true-twin class is split, since its cost in $x_i$ is strictly concave. In a split independent class let $s_i$ be the number of selected external neighbors minus selected external nonneighbors. Varying only $x_i$ gives the cost $\binom{x_i}{2}-s_i x_i$ up to a constant. Deleting one vertex must increase cost, since it lowers the selected cardinality; adding one cannot lower cost. Thus the integer $s_i=x_i$.

Suppose two classes $i,j$ are split. Adding one vertex to each changes the cost by $0+0+c_{ij}$. If they are joined, this is $-1$, contradicting optimality. They must therefore be nonadjacent. Transfer $z$ vertices from the second count to the first, keeping their sum fixed. The cost change from the two one-variable terms is $z(z-1)/2+(-z)(-z-1)/2=z^2$. The mixed term contributes $-z^2$, since $c_{ij}=1$. For $z=\min(n_i-x_i,x_j)>0$ at least one class becomes unsplit; neither the cost nor the selected cardinality changes. This contradicts the choice of support.

For the algorithm enumerate the whole-class subsets $U$ and their costs. For each remaining independent class $i$, let $s$ be the signed neighbor count against $U$. If $0<s<n_i$, evaluate the profile taking all of $U$ and precisely $s$ vertices of $i$. These are all the candidates needed by the structure theorem. For fixed $U$ the full cost and all signed counts take $O(t^2)$ arithmetic operations. The restricted optimum is the minimum among the whole-class candidates alone.

## The sharp rounding coefficient at each split size

If $D=R$ the rounding is exact. Otherwise take the above optimal support, write $b$ for its unique split class size, $x$ for its selected size and $y=b-x$. Both $x,y$ are positive. Rounding down or up gives

$$
0\le R-D\le \min\left\{\binom{x+1}{2},\binom{y}{2}\right\}.
$$

The errors already include $\binom x2$ nonedges internal to the chosen clique and at least $xy$ missing cross edges. Indeed each of the $y$ unselected vertices in this class has at least $x$ selected outside neighbors, by $s_i=x$. Thus $D\ge \binom x2+xy$.

It follows that $(3x+1)R\le (4x+2)D$. To see the best constant, let $q(y)=\min\{x(x+1),y(y-1)\}/[x(x-1)+2xy]$. For $y\le x+1$, this is increasing, as is seen by cross multiplication at consecutive positive integers. The difference of the two cross-products equals $2xy(x+y)>0$ after putting the denominators in the displayed integral form (with the common normalizations as in the verification code). For $y\ge x+1$ the numerator is constant and the denominator increases. The unique maximum occurs at $y=x+1$ and equals $(x+1)/(3x+1)$.

For every $x\ge1$ the coefficient is attained. Join a clique on $x$ vertices to a single independent class of size $2x+1$. Selecting every clique vertex never worsens a fitting clique on this component. With the clique vertices included, the above one-variable formula gives $D=\binom x2+x(x+1)$. Whole-class choices give $R=x(2x+1)$. Isolated vertices may be added freely.

In fact equality for a split size $x$ requires this precise structure. Strict maximization forces $y=x+1$, and equality in the bound for $D$ forces exactly $x$ external selected neighbors, no external selected nonneighbors, and no errors other than the counted ones. Hence the external support is a clique of size $x$ joined to the independent class. Every remaining vertex must be isolated: an edge with such an endpoint would be an extra error of the fitted clique. All $2x+1$ independent vertices belong to the one split class; the clique may be partitioned into any true-twin classes. Conversely these conditions attain equality.

**The two largest positive-distance ratios are $3/2$ and $10/7$.** The largest occurs precisely for a three-leaf star plus isolates with all leaves one class. Excluding that case, a split size $x\ge2$ gives $R/D\le10/7$, since $(4x+2)/(3x+1)$ strictly decreases. For $x=1$ the gap is at most one. If $D\ge3$, the ratio is at most $4/3$. For $D=1$ integer rounding forces $R=D$, and for $D=2$ a strict gap already gives the excluded star. The ratio $10/7$ is attained precisely by a clique of size two joined to one independent class of size five, with any remaining vertices isolated.

## Attribution and scope

The [earlier proof](https://github.com/tharunekam/math-work/pull/494#issuecomment-7501298579) established the universal $3/2$ bound for arbitrary twin classes by randomized rounding and identified its equality cases. The preceding integral argument adds single-split optimality, an exact algorithm, every split-size coefficient, and the second-largest ratio. The [multipartite formula](twin-classes.md) preceded both general-template results. These theorems concern a subsidiary finite fitting problem in the Erdős 77 research program.
