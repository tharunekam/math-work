# A single minor excludes a path-free three-edge matching

Let the marked-edge relation be symmetric and irreflexive. A path seed consists of two adjacent marked edges on three distinct vertices and a third marked edge disjoint from those vertices.

Suppose that three disjoint marked edges have endpoints $a,b$, $c,d$, and $e,f$, and that the graph contains no path seed. If $a$ has a marked neighbour $z\ne b$, then $z\ne a$ by irreflexivity. The marked edges $ba,az$ form a two-edge path. At least one of $cd,ef$ is disjoint from this path, since their four endpoints are distinct and $z$ is their only possible intersection with the path. This contradicts the exclusion of a path seed. Applying the same argument to each of the six endpoints shows that its only marked neighbour is its partner.

Choose any seventh vertex $o$. Every marked adjacency from $o$ to the six endpoints is zero. For the centered integer indicator matrix with entries

$$
G_{ij}=E(i,o)+E(j,o)-E(i,j),
$$

take the five rows $a,b,c,d,e$ and five columns $b,a,d,c,f$. The six partner identities force this submatrix to equal the negative identity. Its determinant is $-1\equiv2\pmod3$. A physical graph whose centered order-five minors vanish modulo three therefore cannot have these three matching edges while excluding a path seed.

In particular, a physical marked graph of maximum degree one on at least seven sites has at most two edges. This applies even when the marked edges have different lengths and the same indicator-minor law holds.

Consequently a bad ten-site graph has a path seed. The calculation needs its 128 initial masks and the five extension levels with $16\cdot32+49\cdot64+53\cdot128+51\cdot256+49\cdot512=48{,}576$ extension masks. This gives 48,704 numerical witnesses. The earlier 52,800-witness computation also enumerated all 4,096 initial matching masks. Tracing the concrete relabelling destinations from the path seeds reaches every catalogue representative except row 17 at six vertices, the perfect matching. The 48,704 count includes all 64 extensions from that row.

The independent labelled replay tests all graphs on four through seven vertices. Among the 2,097,152 graphs on seven vertices, exactly 105 contain three disjoint edges and no path seed. These are precisely the labelled three-edge matchings with one isolated vertex. The replay directly constructs and checks the negative identity for every one of the 105 graphs. The mathematical argument applies whenever a seventh vertex exists.

The direct Lean implication is Erdos132.PhysicalMatchingMinor.impossible in finite/PhysicalMatchingMinor.lean. The finite conditional implication and the exhaustive evidence are joined by Erdos132.PhysicalTenGraph.classify.

From the run directory, the two independent numerical replays use these commands.

```sh
node checks/replay_path_free_matchings.mjs
node checks/replay_path_minor_rows.mjs finite
```
