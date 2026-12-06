# Exact nine-dimensional maximum for the three allowed square patterns

A graph on the Boolean cube is called admissible here if each geometric square has zero retained edges, two opposite retained edges, or three retained edges. In dimension nine its maximum is **1,184 edges among 2,304 available edges**. Exactly **16,450,560** labelled graphs attain it, in four isometry classes. The next two attainable sizes are 1,182 and 1,180. The unrestricted square-free problem also allows one-edge and adjacent-two squares.

The four maximizing classes have the following physical face counts. All four have seven directions of size 160 and two directions of size 32. In precisely those two low-count directions, both parallel eight-dimensional facets attain the eight-cube maximum of 576.

| Tiles | Stabilizer order | Empty faces | Opposite-two faces | Three-edge faces |
| ---: | ---: | ---: | ---: | ---: |
| 34 | 64 | 1,008 | 1,328 | 2,272 |
| 41 | 16 | 1,032 | 1,256 | 2,320 |
| 48 | 192 | 1,056 | 1,184 | 2,368 |
| 48 | 192 | 1,056 | 1,184 | 2,368 |

The last two coordinate partitions are inequivalent. Their orbit sizes follow from the order \(2^9 9!\) of the cube isometry group. The receipt includes complete tile lists and signed facet counts for each representative.

## Which facets must be searched?

The missing-edge components of an admissible graph form a coordinate-subcube partition. Distinct tiles must never fix exactly two common coordinates to opposing bits. Conversely these conditions suffice, as shown in missing_edge_subcube_partitions.md. A tile of codimension \(d\) assigns degree \(d\) to each of its vertices.

In dimension \(n\), a graph of size \(e\) has some facet with at least \(\lceil(n-1)e/(2n)\rceil\) edges. To list all eight-cube graphs of size at least 512 it therefore suffices to prescribe a seven-cube facet of size at least 224. Starting from the 278 six-cube orbits in seven_cube_partition_census.md, the exact completion procedure produces 1,465 such descriptions and 84 seven-cube isometry classes. A one-tile lower six-cube introduces no additional case: either it spans the cube, or the unglued upper six-cube has at most 120 edges and there are just 64 vertical edges.

Completing these seven-cube representatives produces 358 eight-cube isometry classes with at least 512 edges. In particular the only attainable sizes in the inclusive interval from 512 to 559 are 512, 513, 514, 515, 516, 518 and 520. There are 305 classes with at least 520 edges. The receipt gives both orbit counts and labelled counts at every size. If a nine-cube graph has at least 1,180 edges, its largest facet has at least 525 edges. By the preceding gap its size is at least 560. The nine-cube search uses the slightly larger list of all 305 classes starting at 520.

## Exact completion and symmetry

For a fixed lower facet \(P\), choose the tile at the first unassigned vertex of the upper facet. A tile spanning both layers must already be a tile of \(P\). A tile confined to the upper facet forces every lower tile at old separation one to span, since staying on opposite layers would add a second conflict. The procedure inserts these forced tiles immediately. It checks both overlap and separation two against every previously assigned upper tile. A previously rejected span cannot be reintroduced. The lower tiles that have not spanned by completion are precisely the tiles confined to the lower layer. Every admissible completion determines a branch by the first uncovered site.

The partial score includes the horizontal edges and the already determined vertical edges. Each still-unassigned upper vertex contributes at most \((n-1)/2+1\) to that score in an \(n\)-cube. A second bound uses the maximum possible total size of the upper facet and subtracts the already spanned volume from the available vertical edges. In dimension nine we search with a **largest** facet as the lower layer. Hence its own size is also an upper bound for the opposite horizontal facet in this second test. Every isometry class under consideration has a representative satisfying that condition. Some additional presentations can also survive both upper bounds.

To identify isometry classes, each candidate root records its degree and the sorted list of marked-axis data. The data include each direction's size, its ordered facet sizes, its part in the root's tile, and its neighbor's degree. Among roots with the lexicographically smallest signature, enumerate all orderings of the coordinates within equal signatures. Translate the root to zero, relabel by that ordering, and minimize the sorted list of tile mask/value pairs. Equal codes yield an explicit isometry, and all isometric lists have equal codes. The number of presentations realizing the minimum is the stabilizer order. An additional lower-facet stabilizer pass reduces repeated work in dimension eight.

The companion Node program starts from the complete five-cube search and computes the higher-dimensional facet lists. In dimension nine it enumerates sizes 1,180 and above, reconstructs all physical edges and all 4,608 geometric squares of each surviving presentation at size 1,184 or above, then counts distinct maximizers. It rejects each one-edge, adjacent-two or four-edge face directly. This is a reproducible finite computation; the Lean checks on the unrestricted and private-rank variants are separate.

## An explicit family in growing dimensions

There are regular admissible graphs of degree \(3h\) in dimension \(n_h=4(4^h-1)/3\) for every positive integer \(h\). Begin with the eight codimension-three tiles of \(Q_4\) listed in the receipt. Pair parallel tiles that oppose on all three fixed bits, giving four colors. Two distinct tiles with the same color have separation three.

Within an outer four-cube tile of color \(j\), refine using a complete copy of the previous partition on the \(j\)-th of four disjoint new coordinate blocks. Leave the other three blocks free. Different outer tiles of the same color already have separation at least three. For differently colored tiles the fixed new coordinates are disjoint, preserving their old separation. Within one outer tile admissibility follows from the inner partition. Thus \(n_{h+1}=4+4n_h\) and every new vertex has degree \(3+3h\). The second iteration has 64 tiles in dimension 20; the replay checks their coverage volumes and all 2,016 distinct tile pairs.

In particular the largest admissible mean degree is at least \(\tfrac32\log_2 n-O(1)\) in every dimension, by padding with free coordinates. The upper bound \(D^2+D\le4n\) from boundary_orientation_transport.md leaves a gap between logarithmic and square-root growth. For arbitrary square-free \(Q_n\), \(n\ge9\), if \(\delta\) is the proportion of one-edge or adjacent-two squares, averaging uniform nine-faces also yields
\[
p\le\frac{37}{72}+\frac{35}{72}\min(1,4608\delta).
\]
The numbers 1,184 and \(37/72\) belong to the admissible class and its finite restriction bound.

## A finite bound under maximum degree six

Only four of the 358 eight-dimensional classes of size at least 512 have maximum degree at most six. Each has exactly 512 edges and minimum degree at least three. On \(Q_{12}\) with maximum degree six, a random eight-face through a random root gives that root degree at most two with probability at least
\[
\frac{\binom62\binom66}{\binom{12}8}=\frac1{33}.
\]
Indeed the lower tail is smallest at root degree six, where the displayed count is exactly the degree-two event. Every such face has at most 511 edges and all other faces have at most 512. Consequently every admissible graph of maximum degree six on \(Q_{12}\), and by restriction on \(Q_n\) for \(n\ge12\), has
\[
p\le \frac12-\frac1{33792}.
\]

There is also a finite certificate without an ambient degree cap. On any admissible eight-cube, let \(e\) be its edge count and let \(N_{\mathrm{lo}},N_{\mathrm{hi}}\) count vertices of degrees at most two and at least seven, respectively. Every one of the 358 representatives satisfies \(256(e-512)+N_{\mathrm{lo}}\le512N_{\mathrm{hi}}\). This inequality holds automatically at \(e\le511\), since \(N_{\mathrm{lo}}\le256\). Thus the census gives a degree constraint for every eight-cube, including those below the enumerated threshold.
