# A sharp global distance bound on the weighted five-cycle faces

Let $a$ be the vector of normalized nonnegative class masses of a five-cycle blow-up and $u=(1/5,\ldots,1/5)$. Let $L=\sum_i|a_i-1/5|$. The minimum unordered edge energy $m$ over all real half selectors satisfies
$$
m\le \frac1{50}-\frac{L}{80}.
$$
The coefficient $1/80$ is optimal. Equality occurs precisely at the balanced vector and at the five vectors with all mass in one class. On each of the 42 original maximal supports, $L$ is the exact original-vertex $\ell^1$ distance to that support's product of balanced class simplices.

For the proof write $s_i=a_i+a_{i+2}$, $d_i=1/2-s_i$, and $e=\max_i s_i-2/5$. Since $\sum_i s_i=2$, we have $e\ge0$. Set $q_i=d_i-1/10+e$. Then $q_i\ge0$ and $\sum_i q_i=5e$. The identity $a_i=d_{i+1}+d_{i+2}$ gives
$$
a_i-\frac15
=\frac35(q_{i+1}+q_{i+2})-\frac25\sum_{j\notin\{i+1,i+2\}}q_j .
$$
After taking absolute values and summing, every $q_j$ occurs twice in the first term and three times in the second. Thus $L\le(12/5)\sum q_j=12e$.

If every independent pair has mass less than $1/2$, choose a pair attaining $s_i=2/5+e$. Fill that pair and put its residual mass on the neighbor of its smaller endpoint as in the exact minimum formula. This gives
$$
m\le (\tfrac1{10}-e)(\tfrac15+\tfrac e2)
=\frac1{50}-\frac{3e}{20}-\frac{e^2}{2}
\le\frac1{50}-\frac L{80}-\frac{L^2}{288}.
$$
In particular the global linear bound is strict throughout the light chamber away from $u$. Also $e<1/10$ there, hence $L<6/5$. This threshold is exact: along the open segment from $u$ to $(1/2,1/2,0,0,0)$ each independent pair is light and $L$ tends to $6/5$.

When some independent pair has mass at least $1/2$, its minimum is zero. The elementary identity $L=2(1-\sum_i\min(a_i,1/5))$ gives $L\le8/5$, since at least one coordinate has size at least $1/5$. Equality requires all other coordinates to vanish. This gives the claimed sharp coefficient and all its equality cases. In particular the stronger clipped estimate $m\le\max(0,1/50-L/80-L^2/288)$ holds in both chambers.

To identify the distance on an original support, summing within classes can only reduce the $\ell^1$ distance. For the reverse inequality, reduce all capacities proportionally in each heavy class and distribute the needed extra mass in each light class, using any vertex of that class when its original mass is zero. Changes within each class have one sign and total $|a_i-1/5|$, giving distance exactly $L$. If distance is measured to the union of all 42 balanced products, the same linear bound holds since the union contains the product in question. A unit mass on a single original vertex has distance $8/5$ from the union: every balanced weighting places at most $1/5$ on that vertex, and a balanced pentagon through it attains $1/5$.

Run `node verify_weighted_five_distance.mjs` for an independent, integer-only check on three full capacity grids.
