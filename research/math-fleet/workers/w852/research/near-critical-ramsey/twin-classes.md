# Rank fitting on graphs with repeated vertex classes

Suppose a graph is built from nonempty vertex classes of sizes $n_1,\ldots,n_t$. A symmetric binary matrix $T$ prescribes the adjacencies between classes. Its diagonal prescribes the adjacency of *distinct* vertices within each class. Diagonal entries of a fitting matrix on the expanded graph remain free. All statements below allow arbitrary fields and arbitrary directed fitting matrices.

## Exact reduction for directed entry loss

The following identity also holds for a nonsymmetric matrix of prescribed field entries. Define $w_{ii}=n_i(n_i-1)$ and $w_{ij}=n_i n_j$ when $i\ne j$. Then the minimum number of wrong directed off-diagonal entries among rank-at-most-$k$ fits on the expanded graph is exactly

$$
\min_{\operatorname{rank} B\le k}\ \sum_{i,j} w_{ij}\,\mathbf{1}[B_{ij}\ne T_{ij}].
$$

The two minimizations are over the same field. Arbitrary unequal sizes and singleton classes are allowed. In particular a calculation on a $t$-by-$t$ matrix gives the exact directed optimum for arbitrarily large repeated classes.

**Proof.** A matrix $B$ on the classes gives an expanded matrix by copying its entries to the corresponding constant blocks. Copying rows and columns preserves rank because each class is nonempty and restricting back to representatives recovers $B$. Its full directed cost is the weighted expression.

Conversely, take any fit $M$ on the full vertex set. In every nonsingleton class choose a uniformly random ordered pair $(u_i,v_i)$ of distinct vertices, independently across classes. In a singleton use its only vertex twice. Compress to $B_{ij}=M_{u_i,v_j}$. This is a submatrix of $M$, so its rank is at most the original rank. For $i\ne j$, the two entries of the indexing pair $(u_i,v_j)$ are independently uniform on their classes. For $i=j$ in a nonsingleton class the pair is uniform on the $n_i(n_i-1)$ ordered distinct vertices. The singleton contribution has weight zero. Thus the expected weighted cost of $B$ is exactly the original directed cost. At least one representative choice attains or improves it.

The same proof allows any real-valued entry loss specific to the ordered pair of classes. For such losses the identity is an equality of infima unless a minimum is attained. For the wrong-entry count the possible costs are integers in a finite range, so both minima are attained. There is also a deterministic compression procedure. In one class of size $n>1$, let $O$ be the loss outside the class, $r_i$ its external row loss, $c_j$ its external column loss, and $a_{ij}$ its interior loss. Copying the row of $i$ and column of $j$ everywhere in the class, for $i\ne j$, produces cost

$$
O+n r_i+n c_j+n(n-1)a_{ij}.
$$

Averaging over $i\ne j$ recovers $O+\sum r_i+\sum c_i+\sum_{i\ne j}a_{ij}$. Pick any pair whose score is at most that average. After compressing one class, later row and column copying in a different class preserves the constancy already attained in the first. This proves termination after at most $t$ such steps without increasing loss or rank.

## Bounds and a strict gap for unordered-pair errors

For the graph distance studied in this PR, an unordered pair is erroneous if at least one of its two directed entries is wrong. Let $E$ be this cost and let $b$ count wrong pairs in *different* classes for which both directions are wrong. There exists a constant-block fit of at most the original rank and pair cost at most $E+b$. Consequently the unrestricted and constant-block optima differ by a factor of at most two.

To see this, choose the same representatives as above and expand the resulting quotient. In one class the expected number of wrong pairs equals half its original directed error count, which is at most its original pair cost. For distinct classes a union bound on the two directed errors gives at most the count of pairs wrong in exactly one direction plus twice the count wrong in both. The two tests can use different pairs of original vertices. This accounts for the extra $b$.

The gap can be strict over every field. For $K_{2,5}$ the best arbitrary rank-one fit costs eight pairs, while every constant-block rank-one fit costs at least ten. For $K_{1,3}$ these costs are two and three. These are examples of strictness; the universal factor two is an upper bound.

## Exact unordered rank-one distance for every complete multipartite graph

Let $b$ be the largest part, let $A$ be the total number of vertices in the other parts, and set $x=\min(A,b)$. The minimum unordered errors over rank-at-most-one directed fits is

$$
\sum_{i\ \text{outside the chosen largest part}} \binom{n_i}{2}
+ \binom{x}{2}+ A(b-x).
$$

Use the rank-one clique characterization. If $M=uv^\mathsf{T}$, put in $S$ those vertices for which both factors are nonzero. Every edge correctly fitted in both directions has both endpoints in $S$, and a correctly fitted nonedge cannot have both endpoints there. The Boolean clique on $S$ preserves all correct pairs. Rank zero is covered by the empty clique. For a constant-block fit this rounding selects a union of vertex classes.

Let $x_i$ be the number of selected vertices in part $i$. Starting with the empty fitted clique, maximizing the improvement is equivalent to maximizing the number of selected cross pairs minus the number of selected within-part pairs. Adding a vertex in part $i$ changes this improvement by $\sum_{j\ne i}x_j-x_i$. Choose an optimum with the maximum possible number of selected vertices. Every unsaturated part then has $x_i>\sum_{j\ne i}x_j$. At most one such part exists. If there is one, every other part is saturated, so this part is the unique largest. If there is none, all parts are already saturated.

It therefore suffices to include every vertex outside a chosen largest part and select $y$ vertices inside it. The cost is the sum of the other binomial terms plus $\binom y2+A(b-y)$. The increment from $y$ to $y+1$ is $y-A$. This gives the displayed formula, with the adjacent minimizer $y=A+1$ when it fits. For $K_{a,b}$, $1\le a\le b$, the optimum simplifies to $a(b-1)$. Restricting to unions of whole parts in $K_{2,5}$ costs at least ten, attained by the empty clique.

At zero errors the same argument gives an exact rank-budget equivalence for every template, even with singleton classes. A quotient must match an entry precisely when two distinct original vertices realize that ordered pair of classes. Thus exactly the diagonal entries of singleton classes are free. The Lean theorem `zero_error_budget` states both directions for every surjection onto the classes, over every field.

For comparison, when all $n_i\ge2$, the exact zero-error rank is the field rank of $J_t-I_t$. Disjoint row and column representatives expose precisely this minor, and the block-constant fit attains its rank. For $t\ge1$ it equals $t-1$ if $(t-1)1_F=0$ and equals $t$ otherwise. Indeed a kernel vector has all coordinates equal to its coordinate sum.

## Sharp unordered rounding factor for multipartite graphs at rank one

A stronger constant holds for this graph family. Write $D$ for the unrestricted rank-one distance and $R$ for the minimum achieved by constant blocks. When the total size $A$ outside the largest part is positive,

$
(3A+1)R\le (4A+2)D.
$

For each $A\ge1$ equality is attained with $A$ singleton parts and one independent part of size $2A+1$. The universal factor is exactly $3/2$, attained by $K_{1,3}$. With one part the empty clique fits exactly.

If $b\le A$, the optimum already uses whole parts. For $b>A$, put $P=\sum_{i\ne\mathrm{largest}}\binom{n_i}2$. The exact formula above gives $D=P+Ab-A(A+1)/2$. Either take every vertex, or take all vertices outside the largest part. These choices give $R\le P+\min\{\binom b2,Ab\}$. The shared $P\ge0$ can only help the inequality. For $b\le 2A+1$, twice the difference between $(4A+2)(D-P)$ and $(3A+1)\binom b2$ is

$
(2A+1-b)\big((3A+1)b-2A(A+1)\big)\ge0.
$

The second factor is at least $A(A-1)$. For $b\ge2A+1$, twice the difference with $(3A+1)Ab$ is $2A(A+1)(b-2A-1)\ge0$. Finally $2(4A+2)\le3(3A+1)$ for $A\ge1$.

For the stated equality family $P=0$. In any fit rounded to a union of classes, adding any omitted singleton creates no new bad pair because that vertex is adjacent to every other vertex. Thus the best restricted fit includes all singletons and either the whole large part or none of it. At $b=2A+1$ their costs are equal, and both inequalities become equalities. As $A$ increases the exact worst-case factor tends to $4/3$.

## Reproducible checks and formal scope

The executable compares full-matrix enumeration with an independent quotient enumeration over two fields. It also checks expected directed and unordered representative costs separately for each matrix and target, enumerates clique supports for every complete multipartite graph with at most fourteen vertices, and tests the displayed strict gaps using actual left and right factors. Exact counts are in the JSON receipt.

The Lean source proves the exact one-class averaging identity, deterministic existence of distinct affordable representatives, equality of ranks under class replication, the clipped integer minimization for a largest part, and the algebraic certificate for the sharp multipartite rounding factor. The preceding arguments give the graph-level consequences and the factor-two comparison. The native workflow records the compiler output and the named axiom checks for its frozen sources. These subsidiary results belong to the fitting-distance research and do not establish the registered Ramsey exponential limit.

The arithmetic audit recovered the sharp coefficient on all 507 integer partitions through order 14. It examined 3,536,274 clique supports, including 108,088 unions of whole classes, with four positive-distance equality examples. The directed audit covered 33,639,651 matrices across 500 template/rank-budget combinations. The separate expectation test checked 3,160,034 representative compressions across 1,055,729 matrix/target cases. The inequalities and equality family were also independently checked algebraically and against 109,080 integer parameter triples.
