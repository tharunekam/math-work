# A bounded-dimensional witness for disjoint empty squares

Let `H` be a spanning cube subgraph whose square sizes belong to `{0,1,3}`. Let `E` be its empty squares, and write `b(x)` for the number through a vertex `x`. The results on localization require only the following property of `E`. Every three-dimensional prism through a member of `E` has another member of `E`. The graph hypothesis implies this property because the six face sizes of a three-cube sum to twice its number of retained edges, and each nonempty face has odd size.

## A fixed-face localization theorem

For squares `F,G` with disjoint moving directions, let `D(F,G)` count the coordinates fixed to opposite bits by the two squares. Their smallest containing coordinate subcube has dimension `4+D(F,G)`. Fix `G` and suppose there is at least one selected square of disjoint type. Among these choose `F` minimizing `D(F,G)`. Choose the corner `x` of `F` that takes the complement of the bit of `G` on each of the two directions moving in `F`. Then

$$
D(F,G)+1\le b(x).
$$

For each discrepant coordinate `r`, take the three-prism obtained by freeing `r` from `F`. Its opposite parallel square has discrepancy count one smaller, so the second selected square must be adjacent to `F`. Such a square frees `r`, keeps one moving direction of `F`, and fixes the other, say `a`. Its type still has both moving directions outside those of `G`. Minimality forces its fixed `a` bit to differ from that of `G`, since choosing the same bit would decrease the discrepancy count. Thus the second selected square contains `x`. Partners for different `r` are distinct because exactly one of their moving directions is outside those of `F`. Counting `F` along with these partners proves the inequality.

In particular, when `b(x)≤B` for all `x`, the existence of a pair of disjoint moving types forces such a pair inside one coordinate subcube of dimension at most `B+3`. The argument keeps the original `G` fixed. It applies to all finite sets of coordinates.

## The sharp global span

When both squares may vary, some disjoint-type pair spans at most `B+2` directions. Choose a globally minimizing pair `F,G` and write `D=D(F,G)`. If `D=0`, the two squares have a common vertex and its incidence is at least two. Suppose `D>0`. Choose a discrepancy direction `r` and apply the preceding prism argument at `G`. Its partner `G′` exchanges `r` for a former moving direction `k` and fixes `k` to the complement of the bit of `F`. Thus `D(F,G′)=D`: the mismatch `r` was removed and `k` was added. The pair is disjoint-type and minimizing. Its far corner on `F` is the previous corner `x`, since `G′` agrees with `G` on both moving directions of `F`.

Applying the prism argument to the new discrepancy `k` produces a selected square through `x` moving in `k`. The original `F` and its `D` partners all have both moving directions outside those of `G`; none of them moves in `k`. The extra face gives `D+2≤b(x)≤B` and hence `4+D≤B+2`.

### Equality at a positive gap

Suppose the global minimum equals `D=B−2>0`. Denote the moving directions of a minimizing pair by `ab` and `cd`. Let `T` be its mismatch set and `W={a,b,c,d}∪T`. At the far corner `x` of the first square, the root and its original `D` partners already occupy `D+1` of the `B` available incidences. Each exchange of the second square over any direction in `T` requires a face at `x` moving in its lost direction, by the sharp-span argument. Such a face also moves in one of `a,b`, so the single available incidence can cover only one of `c,d`. Rename this lost direction `c`. All the second-square partners then have types `{d,r}` for `r∈T`. By symmetry, label the first-square partners `{a,r}`. The extra face at `x` is either `ac` or `bc`. The far corner `y` of the second square has its root `cd`, the faces `{d,r}`, and one further face of type `bc` or `bd`. None of its faces uses `a`.

If the extra face at `x` were `bc`, pair it with any `{d,r}` face at `y`. Their moving types are disjoint. The points `x,y` differ in every coordinate of `W` and coincide outside `W`, so this pair again has gap `D` and the same far corners. The discrepant coordinate `a` must then appear in a face through `y`, a contradiction. Therefore the extra face at `x` has type `ac`; symmetrically the extra face at `y` has type `bd`. At each far corner the entire graph of empty direction pairs is a star, with centers `a,d` and leaf sets `W∖{a,d}`, respectively. This equality discussion is a mathematical refinement of the formal cardinality statement.

## A common moving direction when B is two

When `B=2`, the sharp theorem localizes a disjoint pair in dimension four. The finite Q4 common-axis theorem for the graph class rules out that pair. Restriction preserves square sizes and can only lower empty incidence. The separate normalized Q5 theorem gives a second proof using the one-sided bound.

Assume the selected family is nonempty. If a pairwise-intersecting family of two-element moving sets has no common element, choose a member `ab`, a member omitting `a`, and a member omitting `b`. The second must be `bc` and the third `ac` for some distinct `c`. Every member intersects all three types, so its moving set lies in `{a,b,c}`. For a coordinate outside this triple, an adjacent prism partner would move that coordinate. Hence the parallel translate of every selected square in every such coordinate is also selected. Transport one representative of each type to external assignment zero. The three squares through that fiber have a common vertex given by the bit fixed at `a` by the `bc` square, at `b` by the `ac` square, and at `c` by the `ab` square. This violates the incidence cap. It follows that a single moving direction belongs to every empty square.

The Lean statements `FaceLocalization.closest_incidence`, `SharpFaceLocalization.sharp_span`, and `SharpFaceLocalization.common_of_zero_gap_exclusion` formalize these coordinate-family arguments. The last theorem takes the zero-gap exclusion as a premise. The four-cube classification and normalized five-cube graph theorem are in separate modules. The arbitrary-dimensional graph-to-coordinate-family interface remains to be checked in Lean.

## Graphs attaining both bounds

Use the signing of the direction-`i` edge at vertex `x` given by `(−1)^(sum of x_j over j<i)`, with retained sign +1. On every square the sign product is −1. In a coordinate subcube `P` with moving directions `{i}∪T`, switch the signs at its vertices so that all its direction-`i` edges are positive. These edges are disjoint, so the choices are consistent. At a vertex outside `P` at distance one from it, choose the switch sign to make its edge to its unique nearest vertex of `P` negative.

Delete the designated positive edges. An internal square using direction `i` has two positive `i` edges before deletion, and its other two edges have opposite signs. Deletion leaves one present edge. A square with an `i` edge in `P` and a moving direction outside `P` initially contains exactly one positive edge: both transverse edges are negative and its sign product is −1. Deletion makes precisely those boundary squares empty. All other squares remain odd. The empty incidence is `n−1−|T|` on `P`, one at its outer neighbors, and zero elsewhere. Several such patches coexist whenever their radius-one neighborhoods are disjoint.

For the global bound take the axis-0 patch through the all-zero vertex with `T={2}` and the axis-2 patch through the all-one vertex with `T={0}`. In every `n≥5` their distance is `n−2≥3`. The global maximum empty incidence is `B=n−2`. Moving types within the same empty family all share its designated deletion axis. Across families, a disjoint pair has types `{0,r},{2,s}` for distinct `r,s` outside `{0,2}`. Its `n−4` common fixed coordinates are all zero on the first square and all one on the second. Consequently every disjoint pair spans `n=B+2` dimensions, and such pairs exist. This attains the global bound for every `B≥3`; in particular incidence three permits disjoint directions in Q5.

To attain the one-sided bound, take `n≥7`, the axis-0 patch at zero with `T={2,3}`, and the axis-2 patch at the all-one end with `T={0,1}`. The patches have distance `n−4≥3` and maximum empty incidence `B=n−3`. Fix the empty square `G` from the second patch with directions `2,3` and all its fixed bits equal to one. Every empty square of disjoint type comes from the first patch; all bits fixed both there and in `G` are opposed. The smallest span among such pairs containing this particular `G` is `n=B+3`.

Run `node face_localization.js` to reproduce the receipt. It checks every face family through Q3, every incidence-capped family on Q4, the global sharp examples through Q10, and the fixed-face sharp examples in Q7 through Q10. The abstract family tests use the second-face-in-each-prism condition directly.
