# Independent Perkel geometry certificate

Uniformly multiplying all 57 model coordinates by $\phi^5$, with $\phi=(1+\sqrt5)/2$, separates every pair of nonincident solids in the published **solid connectors** geometry. The arguments use squared Euclidean distances in $\mathbb Q(\phi)$. They keep the connector and strut cross-sections fixed as each centerline grows. The separate incident-strut certificates cover shared endpoints.

**Sharper verified scale.** The final model can use $\phi^4$. At that scale the conservative capsules separate 13,678 of 13,680 nonincident segment pairs. For the other two, the independently replayed planes in `phi4-independent-replay.json` strictly separate the convex hulls of every allowed rotated, inverted, endpoint-oriented mesh placement. The shapes in the Lean input lie in the independently reconstructed sets. Both supplied integral planes in that input are positive rescalings of the source planes, including the factor of eight for the stored world-coordinate denominator. Run `python research/mse-69180/independent/replay_phi4.py` to reproduce the support intervals for edge-index pairs $(18,71)$ and $(44,100)$.

## Exhaustive distances

Vertex and edge identifiers below are those in the compatible witness. Each minimum is attained by the displayed pair.

| Objects | Pairs checked | Minimizing pair | Exact minimum squared distance at scale 1 | Required distance for the capsule certificate | Smallest nonnegative $k$ passing the strict bound |
|---|---:|---|---|---:|---:|
| Two connector centers | 1,596 | vertices 0 and 9 | $7+11\phi$ | $9/4$ | 0 |
| Connector center and nonincident segment | 9,405 | vertex 0, edge $(18,26)$ | $(1+\phi)/2$ | $7/4$ | 1 |
| Two nonincident segments | 13,680 | $(3,15)$ and $(14,28)$ | $(27-14\phi)/310$ | $5/4$ | 5 |
| Individual centerline length | 171 | $(7,46)$ | $7+11\phi$ | $5$ | 1 |

The squared margin for the closest nonincident struts equals $(-2691+1912\phi)/2480>0$ at $k=5$. At $k=4$ it equals $(-3419+728\phi)/2480<0$. All other thresholds already pass at smaller exponents. Since $\phi>1$, every larger exponent also passes. The failure at $k=4$ concerns the conservative capsule certificate. It does not establish that the actual narrower pieces intersect at that scale.

For a point and a closed segment, the verifier projects onto the supporting line and clamps the parameter to $[0,1]$. For two segments the squared distance is the minimum of a convex quadratic on $[0,1]^2$. The four square edges give four point–segment tests. With segment directions $u,v$, separation vector $w$ from the second initial endpoint to the first, and
$$
 a=u\cdot u,\quad b=u\cdot v,\quad c=v\cdot v,\quad d=u\cdot w,\quad e=v\cdot w,
$$
the interior stationary parameters are $(be-cd)/(ac-b^2)$ and $(ae-bd)/(ac-b^2)$. They contribute a fifth candidate when both lie in $[0,1]$. For parallel directions an affine line through any interior minimizer extends to the boundary at constant squared distance, so the four boundary tests suffice. The comparisons use integer or rational arithmetic only. The sign of $x+y\phi$ is the sign of $(2x+y)+y\sqrt5$. When those two terms have opposite signs, squaring their magnitudes gives an exact order test.

## Fixed-width capsule bounds

The independent verifier checked the 60 face-used connector vertices and 296 face-used strut offset vertices across all 19 historical named families in the published 2018 geometry. The 60 supplied transformations are proper orthogonal matrices. For each family, the mesh prototype axis belongs to the named orbit. Its radius bounds therefore apply to every recorded strut orientation.

The maximum squared connector radius is $11/4-\phi<(9/8)^2$. The largest squared transverse offset from a strut axis is $19/16-\phi/2<(5/8)^2$, and every complete unshifted offset has squared norm at most $19/4+3\phi/4<(5/2)^2$. A near-end offset projects positively on the strut direction. A far-end offset projects negatively before the renderer translates it to the far endpoint. Midpoint offsets can extend by less than $5/2$ in either direction. For centerline length at least 5, each rendered vertex therefore projects into the occupied segment. It lies within the radius-$5/8$ capsule. Convexity of the capsule contains the faces and their bounded solid. These checks justify the three sums of radii in the table. The original challenge XML identifies the style. The numerical mesh verified here is the maintainer's documented 2018 export. [Geometry source](https://gist.github.com/vorth/b6294348ebfb7846d7cbe29f1ec38b9f)

## Graph, orientations, and lengths

The 57 triples in the witness are pairwise distinct in $\mathbb Q(\phi)^3$. Its labels give every element of $\mathbb Z/3\times\mathbb Z/19$ exactly once. Enumerating the relation from Brouwer independently of the edge list gives exactly the supplied 171 distinct undirected edges: $(i,j)$ is adjacent to $(i+1,k)$ when $(k-j)^3=2^{6i}$ modulo 19. [Brouwer's construction](https://aeb.win.tue.nl/graphs/Perkel.html)

For each metadata row the verifier computed its rotated historical prototype, multiplied by the named unit and the signed length factor, and checked equality, coordinate by coordinate, with the endpoint displacement. Every witness edge appears exactly once, and the 17 used names all occur in the original XML. The four numerically named direction entries are unused. At base scale the factors $\phi^2,\phi^3,\phi^4,\phi^5,\phi^6$ occur 8, 14, 55, 70 and 2 times. The factors $2\phi^3,2\phi^4,2\phi^5$ occur 5, 13 and 4 times. At scale $\phi^5$ the exponents increase by five and each direction remains unchanged. These checks establish the listed virtual directions and exact length factors; they do not certify commercial availability of physical kit sizes. [Original question](https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings)

Run the independent verifier with the Python standard library from the workspace root:

~~~sh
python research/mse-69180/independent/nonincident.py
~~~

It reads the two witness files, the original XML and the geometry catalogs. It imports no functions from the reconstruction program or from the incident-solid checker. Its JSON receipt records the input SHA-256s, the exact minima, the minimizing identifiers, and all exact margins.
