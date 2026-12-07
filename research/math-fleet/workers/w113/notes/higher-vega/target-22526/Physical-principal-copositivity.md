# Copositivity on a physical 14-ray region

The terminal region with price flag 2 and path `/56/6/54/35/42/34` admits a lottery of ten original half selectors with unordered edge cost at most $1/50$ everywhere on its closed cone. The table in `principal-copositivity-example.json` records the 14 primitive capacity vectors, all 140 selector endpoints, integer lottery weights, and the full symmetric slack matrix. The accompanying `frontier-2-56-6-copos.json` reconstructs the generators by pulling from the physical 22526 polytope and retains all sibling regions.

For generator $v_i$, put $S_i=\sum_k v_{ik}$. The integer occupancy $y_i^h$ of policy $h$ obeys $0\le y_{ik}^h\le2v_{ik}$ and $\sum_k y_{ik}^h=S_i$. Let $A$ be the literal adjacency matrix of the induced original support. For integer lottery weights $z_h>0$, define

$$
Q_{ij}=\sum_h z_h\bigl(4S_iS_j-25(y_i^h)^T A y_j^h\bigr).
$$

For normalized barycentric weights $\lambda_i$, put $x_i=\lambda_i/S_i$. The expected ordered energy of the physically interpolated half selectors is at most $1/25$ exactly when $x^TQx\ge0$. At least one policy then has unordered cost at most $1/50$. The example has 14 negative off-diagonal entries among its 105 unordered coefficients.

## Exact criterion

For a rational symmetric matrix $Q$, a negative value on the nonnegative orthant exists if and only if some invertible principal submatrix $Q_I$ has $-Q_I^{-1}\mathbf{1}>0$ coordinatewise. Every such vector gives a negative quadratic value by multiplication. Conversely, minimize on the standard simplex. At a negative minimum, stationarity on the relative interior of its supported face gives $Q_I x=c\mathbf{1}$, where $c=x^TQ_Ix<0$. Rescale to $Q_I y=-\mathbf{1}$. If the matrix is singular, let $v\ne0$ lie in its kernel. Symmetry gives $\sum v_i=0$, so $v$ has both signs. Move $y$ along $v$ until one coordinate reaches zero. The remaining positive vector solves the same system on a smaller principal submatrix. Iteration reaches an invertible support. A face containing a row whose entries on that face are all nonnegative cannot solve the negative system.

The production verifier performs fraction-free elimination with an integer right-hand side and exact back substitution. On this physical matrix exactly 11 rows see a negative entry. Of their 2,047 nonempty subsets, 1,040 fail the nonnegative-row screen and 1,007 enter exact elimination. All 1,007 systems are invertible, and each solution has a nonpositive coordinate. An independent Python implementation reconstructs the original graph, verifies all 140 half-mass constraints and 1,680 component bounds, and solves every retained system by rational Gauss–Jordan elimination. Run `python verify_principal_example.py` for that replay.

For numerical discovery with masses $S_i>0$, a negative minimum under $S^Tx=1$ instead satisfies $Q_Iy=-S_I$ after rescaling. Each positive solution yields the value $-1/(S_I^Ty)$. Comparing these exact values supplies a violated barycentric inequality for the next lottery search. The committed certificate uses only integers and the standard-simplex criterion above.

## Decomposing the negative entries

Take the graph whose vertices are generators and whose edges are strictly negative off-diagonal entries of $Q$. All entries connecting different components are nonnegative. The full matrix is copositive precisely when its principal block on every component is copositive. This permits exact principal enumeration on a region with many generators whenever every negative component is small.

The same decomposition applies when searching for a most-negative normalized witness. Write the total barycentric masses in the components as $a_k$. Dropping nonnegative cross terms bounds the objective below by $\sum_k m_k a_k^2$, where $m_k$ is the normalized minimum on component $k$. If $m=\min_k m_k<0$, this is at least $m\sum_k a_k^2\ge m$. A minimizing point on the component attaining $m$ achieves equality for the full matrix.

Two further original price regions have 15 generators apiece. For `/56/6/54/40`, the 12-selector lottery leaves eight adverse pairs, all on one eight-vertex component. Exact rational elimination solved 93 principal systems after screening 162. For `/56/6/54/43`, the 14-selector lottery also leaves a single eight-vertex component with eight adverse pairs. Its 84 retained systems were nonsingular and 171 failed the all-nonnegative-row screen. The other seven generators are isolated in each example. Independent replay is available with `python verify_principal_example.py component-example-40.json` or `python verify_principal_example.py component-example-43.json`. The combined packet `frontier-2-56-6-copos.json` has 27 complete terminal regions and 16 open pieces.
