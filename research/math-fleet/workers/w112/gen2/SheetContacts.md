# Foreign sheet contacts, tree paths and same-ground completion

The signed sheet construction in [ProjectedComponentCompletion.md](ProjectedComponentCompletion.md) can tolerate physical intersections between its selected tree ridges and other sheets. Fix actual injective vertex placements separately within each group. Let I be the list of selected nonapex internal tree ridges, one tree on the chambers of each sheet. Each member of I must avoid the occupied nonapex rows of the original top columns. Between different sheets allow the contacts described below. Keep the projected old-coordinate hypotheses and actual old integral basis completions.

Orient each sheet coherently. In its top-column list replace one root chamber column by the oriented sum of all its chamber columns. This is an integral change of basis with unit determinant. The sum is the desired word supported on the group's chosen old coordinate rows. Consequently every old column and every new sum vanishes on I. In the square with rows I followed by the chosen old rows, and columns the remaining chambers followed by the old tops and sheet sums, the upper-right block is zero and the lower-right block is the prescribed unimodular basis completion. The top-left square D has one row per selected tree edge and one column per nonroot chamber.

On the diagonal, the local blocks D_j are oriented tree incidence matrices with the root column deleted, hence unimodular. If the directed graph with an arrow i to j whenever a selected ridge of sheet i belongs to a chamber of sheet j is acyclic, D is block triangular after ordering the sheets. Thus the original extends on its existing ground. With a chosen ordering, [SheetVertexLists.md](SheetVertexLists.md) only needs to prohibit foreign contacts in one direction per pair. It still prohibits selected tree ridges on original occupied chart rows.

## Test on individual edges

There is a sharper criterion even when the graph on sheets contains cycles. Multiply D on the right by the block diagonal matrix of the D_j inverses. Each selected row now has its own diagonal unit. Its foreign entries in sheet j form a signed tree path. In fact a foreign internal physical ridge separates exactly two chambers of j, with opposite coefficients after coherent orientations. It cannot be a boundary ridge of the signed sheet unless supported on that sheet's old ground. If there are several abstract boundary copies on a coinciding old physical row, their signed incidences sum to zero off the support of the desired word; then the same argument gives a sum of signed paths. Explicitly, pair the positive and negative incidences on that row and express every endpoint difference by the unique local tree path. All private-containing ridges are simple two-chamber incidences. This description uses only actual physical coefficients and integer tree elimination.

Write the resulting matrix as I+P. The determinant factors over the strongly connected components of the directed graph on the selected edges: there is an arrow exactly for a nonzero foreign entry of P. Any acyclic edge graph works, even if the coarser sheet graph has directed cycles. More generally the extension follows when every cyclic diagonal component has determinant ±1. For a simple directed component of length k with edge coefficients c_1,...,c_k, its determinant is 1+(−1)^(k−1) times their product. The identity permutation and the whole cycle are its only contributing permutations. This computation also catches coincident pivot rows, which force a zero determinant. The final actual cone columns complete the basis once the restricted square is unimodular.

## Concrete physical contacts

Two independently triangulated signed sheets on distinct old simplex groups share the chart apex. Relabel n private vertices so that one whole internal n-ridge is shared. Choose a private ridge of the second sheet whose deletion preserves the admissible chamber adjacency graph. The first tree must use the shared ridge and the second tree must avoid it. The first selected row has two physical cofaces in the foreign sheet. No selected second-sheet row touches the first. Each old top supplies a two-row projected column; its sheet supplies the signed word with coefficients (2,1), forming a unit basis on those rows. The exact Bareiss verifier constructs every simplex and every boundary incidence before computing the determinant.

| Dimension | Vertices in the two groups and sheets | Physical square | Signed determinant |
|---|---:|---:|---:|
| 2 | 25 | 64 | 1 |
| 3 | 32 | 126 | −1 |
| 4 | 39 | 208 | 1 |

The subsidiary two-block algebra replay enumerates 18 one-way contacts and 324 two-way contacts on two path trees. Its 180 path-inactive cycles give determinant +1, while the remaining 144 divide evenly between zero and +2. The physical replay above provides the actual simplicial examples.
