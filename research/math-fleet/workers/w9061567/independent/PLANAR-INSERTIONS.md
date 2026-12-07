# Inserting one point into the three planar witnesses

Each of the three ordered fifteen-point configurations in `PLANAR-DELETIONS.md` is maximal subject to the joint requirements of avoiding a true five-cup and avoiding a convex hexagon. Inserting a new point **in any of the sixteen ranks** forces at least one of these outcomes, whatever signs are assigned to triples using the new point, provided the four-point packet condition continues to hold. The result imposes no fixed H3 signs on the insertion and requires no coordinates for the new point.

In an abstract extension, “convex hexagon” means that six ordered points can be partitioned into two monochromatic chains of opposite signs with shared first and last vertex and disjoint interiors. A chain with only its endpoints is permitted and imposes no triple constraints. In the Euclidean plane this characterization is equivalent to the six points being in convex position. For example, once all consecutive triples in the lower chain are true, its edge slopes strictly increase and it lies below the endpoint chord. The upper chain similarly lies above the chord. Conversely the upper and lower hulls of six points in convex position supply the partition. A true five-cup means five ordered vertices with true consecutive triples. The packet condition forces all triples of such a chain to be true; alternatively in the Euclidean setting this follows from increasing slopes.

## Short certificates

Once the signs of the 455 old triples have been fixed by the planar coordinates, 105 new Boolean variables remain. Each is the sign of a triple containing the inserted rank. The following rules hold if the extension satisfies the packet condition, has no true five-cup, and has no convex hexagon.

- On any four vertices, every three positions of their lexicographically ordered packet avoid the alternating words 010 and 101. Forbidding either word gives a three-literal disjunction.
- On any five vertices, at least one of the three consecutive triples is false.
- For any six vertices and any assignment of the four interior vertices to the two chains, at least one consecutive triple of the chain marked true is false, or at least one consecutive triple of the chain marked false is true.

A certificate names only the geometric rules used. They are never added as arbitrary clauses. For each rule the verifier generates its literals, computes all old signs from the integer coordinates, and substitutes previously forced new signs. Each nonfinal rule has exactly one unassigned literal, which must become true. Every literal of the final rule is false.

| Row and insertion rank requiring a split | Triple whose sign is tested |
| --- | --- |
| A, 7 | (0,3,7) |
| B, 7 | (0,6,7) |
| B, 9 | (0,8,9) |
| B, 10 | (1,9,10) |
| C, 8 | (0,1,8) |

The ranks and triples in this table use the complete sixteen-point indexing. Each other case closes by unit propagation alone. In a split case, both sign choices close. The certificate contains 48 cases, 53 branches and 472 geometric rule references. Each branch uses between two and seventeen rules.

To reproduce, run `node verify-planar-insertions.mjs` from this directory. It reads `planar-insertion-certificates.json`. In each rule number the low sixteen bits select the vertices. Tags 0–7 select a packet subsequence and alternating sign, tag 8 selects a five-cup, and tags 9–24 encode the four interior memberships of the six-point hull. The coordinate checker and the insertion checker run independently. The saturation assertion concerns these three explicit configurations; the Lean H3 theorem for all sixteen-point colorings has its own proof.

## Both geometric alternatives occur at every rank

For each of the three rows and each of its sixteen insertion ranks, there are two explicit choices for the height of the new point, at the same horizontal location. One choice creates a true five-cup but no convex hexagon. The other creates a convex hexagon but no true five-cup. Thus neither alternative can replace their disjunction, even after fixing the original planar coordinates and fixing the new point's x-coordinate.

Use `x=d−1/2` in an interior gap of rank `d`, and use `x=−1` or `x=15` beyond the end points. All 96 new heights are integers, listed in `verify-planar-insertion-alternatives.mjs`. The checker doubles all x-coordinates and works with integer determinants. It tests general position and enumerates all 4,368 five-point subsets and all 8,008 six-point subsets of every enlarged configuration. Run `node verify-planar-insertion-alternatives.mjs` to reproduce the 96 witnesses. Their purpose is to separate the two forbidden outcomes; the insertion rank and the original coordinates are the imposed conditions.
