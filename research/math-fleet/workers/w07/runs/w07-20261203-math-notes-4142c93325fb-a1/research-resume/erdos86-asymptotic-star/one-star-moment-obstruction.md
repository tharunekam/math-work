# What a single-star conflict graph can say about the degree moment

For every $m\ge2$, set $n=3m+1$ and $d=2m+1$. There is a probability law on edge labels in a radius-two ball of $Q_n$ with the following properties. Every vertex adjacent to the center has degree $d$, as does the center. All central squares are square-free. The center is the unique maximum feasible choice of incident edges. For every adjacent pair of centers, their entire overlapping edge data have the same law viewed from either center and can be coupled to agree exactly. Yet $d/n\to2/3$, and $[d^2-(n/2)d]/n^2\to1/9$. The laws do not extend to cube graphs. A three-dimensional incompatibility is given below.

## Relation to the proposed inequality

Write $N=2^n$, let $X$ be the degree at a uniformly chosen vertex and let $D$ denote the number of empty squares minus the number with precisely two opposite edges. For a square-free graph the adjacent-edge-pair identity gives

$$\frac{2D}{N}=\mathbb E (X-n/2)^2-n/4.$$

Thus on any sequence of graphs with $\mathbb EX\ge n/2$, the upper bound $D\le o(n^2N)$ is equivalent to $\mathbb E X^2\le(n/2)\mathbb EX+o(n^2)$. Indeed, putting $Y=X-n/2$, the excess in the latter inequality is $\mathbb EY^2+(n/2)\mathbb EY\ge\mathbb EY^2$. In the reverse direction $\mathbb EY^2=o(n^2)$ gives $\mathbb EY=o(n)$ by Cauchy–Schwarz. Either condition gives edge density $1/2+o(1)$. Without the inequality itself, star optimality only says that the center has a largest independent set in its conflict graph with the prescribed tie breaker.

## A locally consistent equality case of the elementary degree bound

Denote the current status of axis $i$ by $s_i$. Let $a_{ij}$ be the status of the edge in direction $j$ at the neighbor in direction $i$, for $i\ne j$. Together these bits are all edges of the induced radius-two ball. Choose a uniform $d$-subset $P$ of the $n$ directions, set $M=[n]\setminus P$ and retain just $P$ at the center. Choose a uniform regular tournament on $P$. Such tournaments exist on $2m+1$ points, for example by cyclically orienting each point to the next $m$. Set

* $a_{ij}=1$ iff $i$ points to $j$ when $i,j\in P$,
* $a_{ij}=a_{ji}=1$ on each mixed pair, and
* $a_{ij}=a_{ji}=0$ on each pair in $M$.

A neighbor in $P$ has degree $1+m+m=d$. A neighbor in $M$ has degree $d$ from the $P$ directions. The central squares on $P\times P$ and on mixed pairs have three retained edges. The squares on pairs in $M$ are empty. The conflict graph on directions joins $i,j$ exactly when $a_{ij}=a_{ji}=1$, making it $K_{2m+1,m}$. Its unique largest independent set is $P$. This satisfies the secondary cost test for every possible alternative of equal size, as there are none. In particular it also satisfies the Hall matching certificate saturating $M$ into $P$.

The elementary bound on actual graphs is sharp at this local law. For a vertex of degree $r$, the sum of the degrees of its retained neighbors is at most $r(n-r+1)+\binom r2$. Among directions to retained neighbors, each unordered pair contributes at most one outer edge. The remaining terms count the reverse edge and at most $n-r$ other directions at each neighbor. Summing gives $3\mathbb EX^2\le(2n+1)\mathbb EX$. The displayed law realizes equality locally with $3d=2n+1$.

## Exactly what the neighboring balls agree on

For centers $v$ and $v^i$ the overlapping cube edges are their two stars plus the $n-1$ parallel $i$-edges at $v^j$, $j\ne i$. These are precisely the three bits $(s_j,a_{ij},a_{ji})$ per $j$, together with $s_i$. Re-rooting at $v^i$ maps each triple to $(a_{ij},s_j,a_{ji})$ and retains $s_i$.

Conditioned on $i\in M$, the triples are $(1,1,1)$ on $P$ and $(0,0,0)$ on $M\setminus\{i\}$. Conditioned on $i\in P$, the triples are $(1,1,0)$ on its $m$ outneighbors, $(1,0,1)$ on its $m$ inneighbors, and $(0,1,1)$ on $M$. These three labelled classes give a uniform ordered partition into three sets of size $m$, by permutation invariance of the choice of $P$ and tournament. Re-rooting interchanges the latter two classes and fixes the first. It follows that the law of the entire overlap, including the parallel edges, is unchanged. Given that overlap, the rest of a neighboring ball may be sampled conditionally. This is pairwise consistency of laws. It supplies no simultaneous extension to three-cubes.

## Concrete failure on a three-cube

Suppose every square of an actual edge labelling is empty or has three edges. Across any absent edge in direction $i$, the status of every other direction $k$ is unchanged. In the $(i,k)$-square, either all edges are absent, or the given $i$-edge is the sole absence. Now choose two missing directions $i,j$ and a retained direction $k$ at one vertex. The $(i,j)$-square there is empty. The status preservation forces all four $k$-edges above its corners to be present. Each of the four side faces contains its bottom absent edge and the two present $k$-edges, so its top edge must be present. This fills the top square, a contradiction. Every local model above has precisely such triples of directions because $m\ge2$.

Consequently the exact star conflict condition, the neighboring degree data, face counts and adjacent-overlap consistency together fail to imply a subquadratic moment bound. A proof on actual hypercubes needs further constraints on how the local data extend simultaneously. The three-cube argument excludes this particular model. It leaves the proposed estimate for actual square-free, dense star optima open.
