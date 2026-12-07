# Extending a 13-point section in a Steiner 2-(66,6,1) design

Let $S$ be a 13-point set on which the three-point block intersections are the 26 lines of an STS(13). Every other block meets $S$ in zero or one point. Let $H$ consist of the points outside $S$ which lie on none of those 26 trisecants, and write $h=|H|$.

**At most fourteen exterior points avoid the trisecants. The section extends to a 27-point 3-arc precisely when fourteen do, and the extension is unique.** At thirteen there is a canonical abstract extension after adjoining a new vertex to the 26-point arc. The actual forty remaining points must have the incidence pattern below.

## Counting the seven partitions

For $y$ outside $S$, write $t(y)$ for the number of section trisecants through $y$. The thirteen blocks through $y$ split into $t(y)$ trisecants, $13-3t(y)$ singleton secants and $2t(y)$ disjoint blocks. This follows by counting the thirteen incidences of $y$ with points of $S$. In particular each block through a point of $H$ has exactly one point of $S$.

At $s$ in $S$, the six section trisecants leave seven singleton secants. They partition $H$ into seven fibers, of sizes $b_{sj}$, allowing empty fibers. Each pair from $H$ shares a unique block and hence a unique fiber in all thirteen partitions. Therefore

$$
\binom{h}{2}=\sum_{s,j}\binom{b_{sj}}{2}
\;\ge\;\frac{13h(h-7)}{14}.
$$

For $h>0$ this implies $h\le14$. At fourteen equality forces every fiber to have size two. The thirteen partitions are exactly a one-factorization of the complete graph on $H$; each edge occurs once. The union $S\cup H$ meets every block in zero or three points. Conversely, any 27-point 3-arc containing $S$ must select all fourteen additional points from $H$.

Both directions of uniqueness hold. To see that a 27-point arc has at most one 13-point section, note first that the 13 blocks on each of its points contain all 26 other points in pairs. Thus the arc induces an STS(27). The complement of any 13-point subsystem supports a binary word even on every triple. Every nonzero such word has weight fourteen: through a point of its support every triple has exactly one more supported point, bijecting the other thirteen supported points with its thirteen incident triples. If there were two different subsystems, their two complement words and their sum would all have weight fourteen. Their supports would intersect in seven points, leaving exactly six points in the intersection of the two subsystems. This intersection is closed under the Steiner product. Every subsystem of size greater than one has odd size because its remaining points pair up about any one of its points.

## Thirteen points in the complement of the trisecants

Suppose $h=13$. The integer minimum number of pairs in a partition of thirteen into seven fibers is six, attained only at sizes $2,2,2,2,2,2,1$. The sum over thirteen partitions is precisely 78, so every partition attains this minimum. Every point of $H$ must be paired with its other twelve neighbors exactly once. Thus it is the lone vertex of exactly one partition. The resulting bijection $f:S\to H$ sends a section point to its lone vertex. Write $D_s$ for the block containing $s,f(s)$. Appending one formal vertex and pairing it with the lone vertex in each color produces a one-factorization of $K_{14}$.

The set $S\cup H$ is a 26-point 3-arc with thirteen double secants, namely the $D_s$. Within the 26 marked points these double secants form a matching. The other incidences comprise the 26 section trisecants and the 78 triples of the form one point of $S$ and two paired points of $H$. In general, each point of any 26-point 3-arc has twelve trisecants and one double secant: its 25 other points fill 13 pairs except for one position. Consequently its induced partial triple system has a unique completion to an abstract STS(27) on adjoining one vertex. The same binary argument shows that a 26-point arc can contain at most one 13-point section.

For a remaining point $y$, let $a(y)$ count the blocks $D_s$ through it and let $b(y)$ count its blocks containing two points of $H$. Counting blocks meeting $S$ in one point, and then counting its pairs with $H$, gives

$$
a+b=13-3t,\qquad a+2b=13,
\qquad b=3t,\quad a=13-6t.
$$

Since $y\notin H$, necessarily $t=1$ or $2$. Counting the $26\cdot3=78$ exterior incidences of the section trisecants across the forty remaining points gives exactly two with $t=1$ and 38 with $t=2$. Each exceptional point lies on seven of the thirteen double secants. Their sets of seven intersect in at least one block, and the pair of exceptional points can lie together on at most one block. Hence they have exactly one common double secant and between them meet all thirteen. Their two unique section trisecants have disjoint section triples: a common section point would have its double secant through neither exceptional point.

This yields a finite test on a proposed near-factorization and section. For each exceptional point let $C\subset S$ be the six colors whose double secants miss it. The two six-sets are disjoint and leave out the common color. Three members of $C$ form its unique section triple. Its other three colors each supply one edge of the near-factorization, and together those three edges must perfectly match the six vertices $f(C)$. A candidate section and factorization without two disjoint six-sets satisfying this test cannot occur with $h=13$.

The unordered pair of exceptional points, the common double secant, and its section point and lone vertex are all intrinsic to the marked section. Its stabilizer acts faithfully on $S$: fixing $S$ pointwise also fixes $H$ via $f$; each of the forty other points lies on at least three distinct paired-vertex blocks already fixed individually. Thus the intersection of any two of those blocks fixes that point. In particular an element acting without a fixed point on $S$, including a 13-cycle, cannot preserve this marked configuration.

## Twelve points and an integer constraint

For $h=12$, the minimum per partition is five pairs and the total is 66. Precisely twelve partitions have the minimum fiber multiset $2^5,1^2$. The last has six pairs, and its sizes are either $2^6,0$ or $3,2^3,1^3$. These possibilities follow directly by listing integer partitions of twelve of length at most seven. In the first case the 25-point union is a 3-arc. In the second exactly one block meets it in four points.


## A factorization obstruction independent of the section labels

Delete the fixed vertex of the regular order-thirteen action in each of the fourteen thirteen-symmetric one-factorizations of $K_{14}$. Apply the two-six-set test above with all $\binom{13}{3}$ triples admitted. This relaxes the requirement that the three remaining colors must form an actual section line. In starter class 28 (full group order 39), precisely 221 six-sets have three suitably colored pairwise disjoint edges. **No two of those 221 six-sets are disjoint.** Thus the factorization with this distinguished hole cannot support the thirteen-point near-extension for any labelling or type of the section. Deleting a moving vertex from the same factorization gives 551 disjoint pairs. Those pairs also calibrate the distinction between the two vertex orbits. [Literal factorization tables](prime-factorizations/thirteen.json) · [Reproducible calculation](section-extensions.cjs)

The output lists the least starter in its affine class, group order, number of eligible six-sets and unordered disjoint pairs for the fixed vertex, and the same two counts for one moving vertex. Transitivity on the thirteen moving vertices gives the results for every possible choice of hole. The calculation can be repeated with `node section-extensions.cjs` from this directory.

## Consequence at a physical plane

In a prospective (133,3,13) geometry fix a physical plane $P$ and a point $x\notin P$. The rays through $x$ form the point set of the residual Steiner 2-(66,6,1) design. The thirteen rays from $x$ to $P$ give the marked section above. Each of the other 53 rays is a physical line disjoint from $P$. Its value $t$ counts the physical lines of $P$ coplanar with that ray, since each such line spans a unique plane with $x$. At most fourteen of the 53 rays have $t=0$. Exactly thirteen such rays force the exceptional pair and the complete matching data above. For fourteen, the other 39 rays each have $t=2$, since every singleton secant contributes exactly two of the fourteen avoided directions and $2(13-3t)=14$.

The bounds concern the local incidence requirements of a prospective geometry. The existence of the full 133-point system remains open.
