# Twelve full-dimensional regions of the Vega13 probability simplex

Let $u$ be the uniform probability on the thirteen registered vertices. An ordered transfer $(i,j)$ moves mass from $j$ to $i$. A maximal transfer moves $1/13$. A half-transfer moves $1/26$.

**Theorem.** There are twelve explicitly specified convex polytopes in the mass-one simplex, each of affine dimension twelve. Their union contains the entire segment from $u$ to each of the 156 maximal transfers. Every capacity in the union admits a mass-one-half selector whose unordered energy on the original graph is at most $3/169$. Every nonnegative probability vector at L1 distance at most $38/4225$ from the union admits a half of unordered energy at most $1/50$.

## Regions and arithmetic

Each row of `polytopes.json` defines one convex hull. Its vertices are $u$, the listed 48 or 50 maximal transfers from $u$, and the listed half-transfer. For a capacity vector $c$ in integer units of $1/26$, the row's policy fills the six vertices of its mask $M$, puts the residual $13-\sum_{k\in M} c_k$ on its pivot, and puts zero on all other vertices.

Let $Q(x,y)$ sum $x_i y_j$ over the 56 ordered edges. The replay uses the literal original edge list from `../FourBallSelectors.lean`, whose equality to the registered adjacency was checked by the original `VegaFourBall.exact_edges` declaration. It verifies all 608 integer coordinate boxes and half-mass identities. For each region it checks every ordered pairing of its vertex selectors. All 30,816 mixed controls are integers between zero and 24 inclusive.

Every region lists eleven transfer directions of step two and one step-one direction. Subtract the uniform vector and omit coordinate 12, which is determined by total mass. Each resulting $12\times12$ integer matrix has determinant $2048$ or $-2048$. This proves full dimension in the probability simplex. The twelve lists together contain every ordered pair of distinct vertices.

## Continuous argument

For barycentric weights $\lambda$ with nonnegative entries and sum one, mix the listed selectors $x_a$ using the same weights as the capacity vectors. Coordinatewise inequalities and the half-mass equation survive averaging. Bilinearity gives

$$Q\left(\sum_a\lambda_a x_a,\sum_b\lambda_b x_b\right)
 =\sum_{a,b}\lambda_a\lambda_b Q(x_a,x_b)
 \le 24\left(\sum_a\lambda_a\right)^2 = 24.$$

After scaling back to probabilities and counting undirected edges once, this is $24/(2\cdot26^2)=3/169$. Since every polytope includes $u$, it contains each radial segment to its listed maximal transfers. The already checked `VegaTransport.transfer` and `VegaTransport.deficit_le_half_l1` increase unordered energy by at most one quarter of the L1 perturbation for normalized nonnegative capacities. The stated tube radius follows from $4(1/50-3/169)=38/4225$.

Every interior point of every listed polytope has an unordered half of cost strictly below $3/169$. In region order, the full-transfer atoms $(1,8),(2,8),(1,12),(3,11),(8,0),(1,3),(2,6),(2,5),(1,3),(1,12),(8,0),(3,11)$ each give a self-pairing of 12. For such an atom $z$ and an interior point $w$, choose $0<e<1$ small enough that $(w-ez)/(1-e)$ remains in the polytope. In the associated convex mixture the squared coefficient $e^2$ multiplies 12 and all other ordered terms are at most 24. The resulting unordered cost is at most $3/169-(3/338)e^2$.

Run `node verify_polytopes.mjs` to reproduce `polytopes-checked.json`. The numerical and determinant certificates use exact arithmetic. The separate Lean elementary-segment source and its hosted request cover the individual segments.
