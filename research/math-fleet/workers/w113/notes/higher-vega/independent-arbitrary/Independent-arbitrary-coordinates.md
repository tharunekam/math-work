# Arbitrary weights on an independent set with a common outside weight

Let $I$ be any independent set of the original sixteen-vertex Vega graph. Assign arbitrary nonnegative real weights to the vertices of $I$ and a common nonnegative weight to every vertex outside $I$. Normalize the total mass to one. The least unordered edge energy of a half satisfies

$$m(w)\le\frac5{256}=\frac1{50}-\frac3{6400}.$$

The marked coordinates may be larger or smaller than the outside mass, even within the same weighting. Up to six marked coordinates can vary independently. The earlier uniform-plus-independent-excess theorem assumes that every marked weight is at least the common outside weight and gives a sharper numerical constant on that restricted region. The present statement includes all deficits.

Every independent set is contained in a maximal independent set. Additional marked sites can retain the common outside mass. The exact enumeration finds 30 maximal independent sets on the 41-edge physical graph. Four explicit graph automorphisms group these sets into eleven orbits. The arithmetic below treats ten representatives of sizes five and six. A separate four-simplex certificate handles the remaining representative, covering both size-four masks. Each of the four permutations is checked on all ordered pairs of original vertices.

## An interval of outside weights

Fix $I$ and let $L=16-|I|$. Write $x$ for the weight of each vertex outside $I$ and $\xi=Lx$ for their total mass. When $\xi\le 1/2$, the marked set is independent and carries at least half the total mass. A selector of cost zero can be taken entirely in it.

On $1/2\le \xi\le1$, write the weights on $I$ as $(1-\xi)y_i$, where the nonnegative $y_i$ sum to one. At $\xi=1$ any choice of $y$ describes the same weighting. The certificate uses two sorts of feasible allocations. Both use a fixed full outside mask $F$ and leave every other outside site unused except the pivot $p$ when present.

* In the first allocation a present pivot receives $x/2$. Put $g=2|F|+\mathbf 1_{\{p\ \mathrm{present}\}}$. Distribute the remaining mass $(1-gx)/2$ over the independent set according to $y$.
* In the second, fix a fraction $\alpha\in\{0,1/4,1/2,3/4,1\}$ and take $\alpha$ of every original marked weight. The outside pivot receives $1/2-\alpha+(\alpha L-|F|)x$, completing the half.

At a fixed marked atom $y=e_i$, every coordinate of either allocation is affine in $\xi$. The checker reconstructs both endpoints of each interval on the original sixteen vertices and verifies half mass and the capacity constraints. Interpolation supplies the whole interval.

For fixed $\xi$ and arbitrary $y$, the outside allocation is independent of $y$. The marked contribution to energy is affine in $y$ because the graph induces no edges inside $I$. It is therefore enough to bound energy at one marked atom at a time. Each interval has a rational probability mixture of feasible physical policies. The same mixture works at all marked atoms. For each atom the checker computes the two diagonal and one polarized endpoint energy of that mixture from the literal edges. It checks the exact quadratic maximum, including a stationary point in the interval when applicable. At least one physical allocation has cost at most the average. Covering all ten representatives requires 96 intervals, 183 policy entries and 1,470 quadratic controls.

## Two independent four-sets

For mask 27136 the marked vertices are $9,11,13,14$. Divide the graph into five groups consisting of those four singletons and their common-weight complement. Sorting the five per-site masses gives 120 parameter orders. In each order its capacities are a convex combination of the uniform weights on its five nested initial groups. If their weights are $c_1\ge\cdots\ge c_5\ge0$, the coefficient of the $k$th such uniform weighting is $|S_k|(c_k-c_{k+1})$, with $c_6=0$.

For each order the data give five physical corner halves. Their affine combination stays feasible. The checker maximizes its quadratic cost on all 31 nonempty simplex faces using exact integer determinants. Interior stationary maxima are included when the tangent Hessian is negative definite. A flat interior maximum also occurs on a proper face. The largest value returned is $19/1054$. The explicit graph automorphism carries the result to mask 38144. No subdivision is required here.

## Neighborhoods and finite graphs

The resulting uniform bound applies to every finite graph mapping to this host with the stated normalized fibre sizes. Pull the fractional half back proportionally in each fibre and round by coordinate transfers. Original edges form a subset of the corresponding host blow-up edges.

The inequality $m(w')\le m(w)+\|w'-w\|_1/4$ follows by trimming and refilling a half. Thus the usual $1/50$ bound also holds throughout L1 distance $3/1600$ of this family, with strict inequality at smaller distances. For a fixed maximal independent set, its distance from any normalized sixteen-coordinate weighting is the sum of the absolute deviations of the unmarked weights from their own mean. Replacing those weights by the mean and retaining the marked weights realizes the distance.

Run **node replay.mjs** beside the physical packet and the neighboring original Vega16 Lean source. The script checks the original graph identity, the exhaustive maximal independent sets, the automorphisms, the exact interval coverage, and all four-site simplex maxima.
