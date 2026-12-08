# Asymmetric sparse halves near the Grötzsch reflection domain

Let the Grötzsch graph, its 114,965 terminal simplices and the ordered bilinear edge form $B$ be as in the independently replayed reflection certificate at `966ec6d223a969e9d941e9232535dccb730faa03`. Let $p=\sum_i a_i p_i$ be any point of one of those closed simplices. Choose an arbitrary normalized nonnegative weighting $w$ (it may be asymmetric) such that both $w$ and $p$ assign at most $2/5$ to each independent set. Write $D(w,p)=\frac12\sum_v|w_v-p_v|$. If all seven barycentric coefficients are at least $\theta$, then $w$ has a half of ordered energy at most $1/25$ whenever

$$D(w,p)\leq (33/1280)\theta^2.$$

At each terminal barycentre the permitted radius is $33/62720$. On the central half of each simplex, obtained by shrinking towards the barycentre by a factor of two, the common radius is $33/250880$. If $w$ has no independence restriction, replace $33/1280$ by $33/1600$.

The same conclusion holds with radius $(3/163840)\beta^2$ where $\beta$ is the fifth-largest barycentric coefficient in the selected terminal simplex. Thus, apart from a finite union of simplices of dimension at most three, *every* point in the six-dimensional reflection domain has an open neighborhood of possibly asymmetric weightings with a sparse half. The smaller exceptional simplices describe where this certificate may be sharp. They do not assert that the true minimum is sharp there.

## Exact finite calculation

For the seven selected endpoint halves $h_i$, put $g_{ij}=1/25-B(h_i,h_j)$. The original checker establishes nonnegativity of every $g_{ij}$. The separate checker converts all coordinates to integer ticks with common denominator 23,040 and recomputes all edge energies. Across 114,965 leaves, the least value of $\sum_{i,j}g_{ij}$ is exactly $33/1600$. With $h=\sum_i a_i h_i$, its energy is therefore at most $1/25-(33/1600)\theta^2$. At least one of the 49 inequalities is strict in every leaf, and all 49 are strict in 85,337 leaves.

A set of indices supports a zero weighted gap only if every loop and every pair in it has zero gap. The checker enumerates all maximal such sets and finds 22,774 occurrences, each containing at most four indices. Their hulls have dimension at most three. Among the five largest barycentric coefficients there must consequently be an ordered pair with positive gap. Its gap is at least $3/204800$, the exact smallest positive polarized gap in the full packet. This proves the fifth-coefficient estimate with margin $(3/204800)\beta^2$. Some tight cliques cross the strict interior of the original polytope.

## Transferring a half to an arbitrary weighting

Given a feasible half $h\le p$, put $b_v=\min(h_v,w_v)$ and $e=1/2-\sum_v b_v$. Then $e\le D(w,p)$ since $h\le p$. Redistribute this deficit by setting $h'=b+[e/(1/2+e)](w-b)$. This is feasible for $w$ and has mass $1/2$. The positive part of $h'-h$ has total at most $e$. Symmetry and bilinearity give $B(h',h')-B(h,h)=B(h'+h,h'-h)$. At each vertex, the sum of $h'+h$ over its neighbors is at most one. The neighbors of a vertex form an independent set in the triangle-free Grötzsch graph, so this coefficient is at most $4/5$ under the two independence assumptions. Dropping terms with negative increments bounds the energy increase by $(4/5)D(w,p)$. This establishes both transfer radii. The direct bound by $D(w,p)$ gives the unrestricted-weight version.

Run `python audit_slack.py ../grotzsch-reflection/certificate.json.xz` and compare the JSON result with `receipt.json`. The program uses only Python's standard library, independently reconstructs the adjacency lists, and verifies 366,564 distinct ordered normalized half-vector pairs. This is exact finite evidence and a proof over real weights. Native checking of the underlying reflection theorem is running in `47987388959`. The separate 991-root ten-class native aggregate is running in `47988183201`.
