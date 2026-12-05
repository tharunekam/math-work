# A pair-degree obstruction for disjoint signed blocks of triples

Let V be a set of N vertices, and partition its unordered triples into blocks. Give each triple an arbitrary sign and independently flip all signs in each block with a fair coin. Let D be the maximum, over a block and an unordered pair of vertices, of the number of triples in that block containing the pair.

For N ≥ 10 and 3 ≤ k ≤ N, at least the following fraction of the k-subsets meet each block in at most one triple.

$$
1-\frac{D}{N}\left(\frac{k^4}{2}+\frac{k^5}{2}+\frac{k^6}{9}\right).
$$

A negative expression can be replaced by zero. Each such subset is monochromatic with probability $2^{1-\binom{k}{3}}$ for every sign assignment. In particular, whenever $Dk^6/N\to0$, the signed model's expected count is at least $1-o(1)$ times the independent-triple mean. The obstruction applies to arbitrary block partitions.

## Counting the collisions

For j=0,1,2 let $D_j$ be the maximum number of triples of a block containing a specified j-set, so $D_0$ is the maximum block size and $D_2=D$. Let $B_u$ count unordered pairs of distinct triples from the same block with union of size u. These counts satisfy

$$
2B_4\le3\binom N3(D_2-1),\qquad
2B_5\le3\binom N3(D_1-1),\qquad
2B_6\le\binom N3(D_0-1).
$$

For the first inequality choose one of the two triples, one of its three pairs, and another triple in its block containing that pair. A pair of triples with union size four has exactly one common pair. For the second inequality choose one vertex of the first triple. Every pair with union size five has exactly one common vertex. Pairs with a two-vertex intersection can also enter the upper bound. For the third inequality allow every other triple in the same block. Each unordered pair has two possible choices of the first triple.

The probability that a fixed u-set belongs to a uniform k-set is $(k)_u/(N)_u$, zero for k<u. Thus the expected number of same-block pairs in a random k-set is exactly $\lambda=\sum_{u=4}^6 B_u (k)_u/(N)_u$. A non-rainbow k-set contains at least one such pair, so its probability is at most $\lambda$. The displayed inequalities imply

$$
\lambda\le
\frac{(D_2-1)(k)_4}{4(N-3)}
+\frac{(D_1-1)(k)_5}{4(N-3)(N-4)}
+\frac{(D_0-1)(k)_6}{12(N-3)(N-4)(N-5)}.
$$

In a block, sum its pair-degrees over pairs containing a given vertex. Each incident triple contributes twice, so $D_1\le(N-1)D_2/2$. Summing vertex-degrees yields $D_0\le ND_1/3\le N(N-1)D_2/6$. For N≥10 each factor N−j in the denominators above is at least N/2. Substitute those inequalities and $(k)_u\le k^u$ to obtain the claimed fraction.

## Permutation groups

Suppose the blocks are the orbits of triples under a finite permutation group G acting on V. Let h be the maximum **pointwise** stabilizer size of an ordered pair of distinct vertices. For any two ordered pairs $(x,y)$ and $(u,v)$, the set of group elements sending the first to the second is either empty or a coset of the pointwise stabilizer of $(x,y)$. It therefore has at most h elements, whether or not the action is transitive.

Fix a triple T and a target pair $(u,v)$. To send T to a triple containing that pair, select which two distinct vertices of T map to u and v in that order. There are six choices and at most h group elements per choice. Multiple elements may produce the same image triple, so its orbit has pair-degree at most 6h. The double counts above then give $D_1\le3h(N-1)$ and $D_0\le hN(N-1)$.

It follows that the fraction of non-rainbow k-sets is at most $(20/3)hk^6/N$. Along any sequence with $hk^6/N\to0$ and $\log N/k^2\to\infty$, the expected count tends to infinity for every sign assignment. Indeed it is at least $(1-o(1))\binom Nk 2^{1-\binom{k}{3}}$, and $\log \binom Nk\ge k\log(N/k)$. Thus these orbit models cannot certify the unbounded Ramsey-ratio route by a first moment. This includes every sharply two-transitive action, for which h=1. It also covers dihedral actions, including even order cycles whose antipodal pair can have pointwise stabilizer of size two. The obstruction alone gives no conclusion for partitions with sufficiently concentrated pair-degrees, such as anchoring a triple at its first two vertices.

The converse necessary condition can be useful when designing blocks. If an assignment has expected count strictly less than one, the proportion of rainbow k-sets is strictly less than $2^{\binom{k}{3}-1}/\binom Nk$. Provided the right side is less than one, this implies

$$
D > \frac{9N}{10k^6}\left(1-\frac{2^{\binom{k}{3}-1}}{\binom Nk}\right).
$$

The constants are elementary and coarse. In particular, this bound does not test whether a concrete deterministic colouring has a monochromatic k-set.

## Independent arithmetic checks

Run `python check_group_obstruction.py`. The output is archived in `group-obstruction-checks.json`. It enumerates actual orbits, all same-block unordered pairs of triples, all pointwise pair stabilizers, and the three maximal incidence degrees for dihedral actions of degrees 6 through 17 and the affine groups on fields of orders 7, 11, 13 and 17.

For prime q an independent method identifies an orbit from the at most six ratios $(z-x)/(y-x)$ obtained by permuting a normalized triple $(0,1,r)$. If its ratio set has size d, every ordered pair admits exactly d third vertices in that orbit. Its pair-degree is d, its vertex-degree is $d(q-1)/2$, and its size is $dq(q-1)/6$. Exact pair counts follow by summing the binomial coefficients of the pair-degrees, vertex-degrees and orbit sizes. The common-intersection correction subtracts $2B_4$ from the vertex-degree sum for $B_5$ and $B_4+B_5$ from the size sum for $B_6$. This computation agrees with full group enumeration on all four small fields and provides exact expected counts of colliding pairs for fields through q=65,537. It verifies the finite instances independently of the analytical argument.

At q=65,537 the affine calculation gives a rainbow fraction at least 9,347,283,628,780 / 9,381,640,254,259 for k=5 (over 99.63%) and 489,911,404,753 / 1,340,234,322,037 for k=10 (over 36.55%).
