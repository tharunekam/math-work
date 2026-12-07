# Every segment of the original 14,367-ray pole cone

Let $V$ be the list of all primitive extreme rays obtained from the original sixteen-site guard of representative 298. For any two elements $x,y$ of $V$ and coefficients $s,t\ge0$, the weight $w=sx+ty$ has a physical half of unordered energy at most $W^2/50$, where $W=\sum_i w_i$. For a nonzero weight on any of these cones, equality holds precisely when the positive induced weighted graph is a complete blow-up of the pentagon with mass $W/5$ on each class.

The statement applies to all 103,198,161 unordered pairs. It includes pairs which do not span a two-dimensional face in the original polytope.

| Proof for the closed segment | Pairs |
|---|---:|
| Containment in an earlier full-dimensional physical hull or its reflected copy | 98,794,076 |
| Strictly sparse interpolation from the best individual catalogue choices | 1,936,375 |
| Strictly sparse interpolation from another pair of the 15 physical choices | 2,467,412 |
| Strictly sparse interpolation from two additional physical half vectors | 206 |
| Exact balanced complete pentagon on the union of the two supports | 92 |

The four original hulls use the spectral-preserving, spectral-strict, averaged-strict and symmetric-strict certificates. The preserving hull has its sharp physical locus recorded in `Pole-298-global-compared-regions.md`. The remaining hulls have strict uniform inequalities. Their reflected copies are actual symmetries of the graph and chamber.

For endpoint $x$, write $M_x=\sum_i x_i$ and take a doubled half $0\le u\le 2x$ with $\sum_i u_i=M_x$. Use $v$ for the selected doubled half of $y$, and $A$ for the adjacency matrix. The physical interpolant at $sx+ty$ is $(su+tv)/2$. Its deficit from $W^2/50$, multiplied by 200, has diagonal coefficients $a=4M_x^2-25u^TAu$, $b=4M_y^2-25v^TAv$, and mixed coefficient $2c$, where $c=4M_xM_y-25u^TAv$. Strict positivity when $s,t>0$ holds if $a,b\ge0$ and either $c>0$, $c=0<a+b$, or $c<0$ with $c^2<ab$. The replay checks each of these alternatives on the actual integral vectors.

For the last 92 pairs the physical open support has five neighborhood-twin classes. The replay verifies each of the 25 within-class and between-class adjacencies, the 2-regular five-site quotient, and each endpoint's five equal class masses. In a balanced pentagon, a minimizing half can saturate all but one of the five aggregate coordinates. Indeed, varying two unsaturated coordinates with their sum fixed gives a concave quadratic when they are adjacent and a linear function otherwise. In units of one class mass, the minimizing half therefore has two 1s, a single 1/2 and two zeros. Direct inspection of the cycle gives minimum unordered cost 1/2 in these units, attained by selecting two nonadjacent full classes and half of a third that sees exactly one. This gives $W^2/50$ as claimed. The previously verified 26 sharp single rays handle the axes.

For a fresh replay, run `node emit-pole-298-global-comparison.mjs TEMP` and `node emit-pole-298-segment-halves.mjs TEMP` from this directory to regenerate all physical weights and catalogue choices. Then run `OPENBLAS_NUM_THREADS=1 python verify-pole-298-all-segments.py TEMP .`. The only supplementary numerical input is `pole-298-segment-responses.json`, consisting of the 206 explicit pairs of true doubled halves and 92 balanced-pair indices. The independent checker proves complete membership by counting the exact binomial coefficient and consuming every supplied response exactly once.
