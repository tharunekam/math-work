# A finite palette of persistent weak twin directions suffices for the root

Let A be a weak set of nonnegative integers, meaning that no equality of two triple sums uses six distinct entries. For a positive h call an h-edge a pair (a,a+h) of A. Use the [rich-direction matching and disjointness theorem](WeakTripleTwinStability.md): a direction with at least sixteen edges is a matching, and the endpoint pools of distinct such directions are disjoint.

Fix rich directions h₁,…,hᵣ. If the **union** B of their low endpoints has positive lower cubic growth, there exists an ordinary B₃ set of positive lower cubic growth. The contributions of the individual directions may fluctuate arbitrarily. This extends the single-direction extraction in [WeakSupportGapRootEquivalence.md](WeakSupportGapRootEquivalence.md). Together with its two-sheet example, it gives another equivalent existence formulation of the unrestricted problem. It does not assert that every weak set has a suitable finite palette.

## Encoding the colors and removing lower-order collisions

Give each low endpoint a the index j of its rich direction. Its color is unique by disjointness. Let τⱼ=4^(j−1), M=3·4^(r−1)+1, and encode a as e(a)=M a+τⱼ. This embedding preserves the order of all low endpoints. Two encoded equal sums of two or of three terms have equal underlying sums by division by M. They also have equal color multisets by the base-four expansion of their tag sums; three equal digits are allowed.

The encoded set is Sidon. Shared terms cancel. In a nontrivial pair equality with disjoint supports, at least one side consists of distinct bases, since 2a=2b implies a=b. If one side uses a doubled base, both sides have only its color h, by equality of tags. Lift the doubled base as low plus high, and keep the opposite pair low. If both sides consist of distinct bases, choose a color h occurring on the first side and lift exactly one occurrence on that side; keep the opposite pair low. Thus the first actual pair gains h and the opposite pair gains zero. Append the low end of a fresh h-edge to the former and its high end to the latter. These are six distinct vertices of A with equal sums. Distinct bases use disjoint two-point fibers, also across colors. A fresh edge exists because at most four old fibers have been used and h has at least sixteen disjoint edges.

All non-diagonal three-multisets of encoded values have distinct sums unless the multisets coincide. A shared entry reduces to the Sidon result. If the base supports are disjoint, choose exactly one high sheet in **each occurring color on both sides**. For a doubled base, use one high and one low copy there. This is possible since a non-diagonal triple has at most one double, and each color occurs on both sides with the same multiplicity. All six resulting vertices are distinct. Each side gains Σh over its occurring colors, so their sums are equal in A, another contradiction.

Only comparisons of 3e(a) with a non-diagonal encoded triple remain. Each 3e(a) has at most one such competitor by the preceding paragraph. Give e(a) a directed edge to the maximum element of its competing triple, which is larger than e(a) since e(a) is its mean and the entries are not all equal. Scan in increasing order and keep a vertex unless some earlier kept vertex points to it. Each rejected vertex charges a distinct earlier kept vertex because outdegree is at most one. The kept set has at least half the vertices of **every** prefix. It contains no whole competing triple together with its diagonal source. This is an ordinary B₃ set and retains positive lower cubic growth.

## Finite varying palettes

Let (Aₙ) be finite weak sets, each with at most r chosen directions of at least sixteen edges in that finite set. Permit the actual directions and the finite sets to change with n. Suppose their unions of low endpoints contain increasing rows of lengths kₙ→∞ with bᵢ≤D i³ for all ranks i in each row, for common finite r,D. The encoding and deletion can be restricted to each such row; the rich matches that supply the six-distinct contradiction may use any members of Aₙ.

After deletion at least ⌈kₙ/2⌉ entries remain. Its i-th entry occurs at original rank at most 2i, hence is ≤8MD i³+4^(r−1) for fixed M. These B₃ rows have a common cubic deadline at every rank. Finite branching and subsequence diagonalization give an infinite ordinary B₃ row with that deadline. A single large final-count estimate without all the intermediate deadlines would not support this compactness passage.

Conversely any ordinary positive-lower-growth B₃ set gives the established one-color example {4b,4b+1}. Thus even the varying finite-palette condition under these uniform deadlines is equivalent to existence of a counterexample to Erdős 41. The earlier 11/16 support-ratio condition is a sufficient way to find one fixed persistent direction; the present statement allows several colors and imposes its density hypothesis on their union.

## Sharpness of the 11/16 threshold for detecting one fixed direction

Start with any infinite ordinary B₃ set B and any coloring of its base points by finitely many colors j. Choose distinct positive odd shifts hⱼ and an integer M>3 max hⱼ. Make the two-sheet weak set

    A={M b, M b+h_(color(b)) : b∈B}.

A triple equality identifies the three underlying bases as a multiset by division by M and B₃. A comparison involving six different vertices must therefore have three distinct bases on each side, with opposite sheet choices over each corresponding base. Equal sheet sums are impossible: together the two sheet sums add to a sum of three odd numbers. Thus A is weak. Its pairs occur consecutively in the ordinary ordering. For an old gap between different fibers, writing it as M(b'−b) plus a correction of absolute value at most max hⱼ determines b'−b uniquely. A Sidon base has at most one ordered pair realizing this positive difference, so at most four actual inter-fiber edges give that gap. Every rich shift is a designated color shift.

On a prefix of m complete fibers with color counts mⱼ, its restricted triple-sum support is exactly

    8 binom(m,3) − 2 Σⱼ binom(mⱼ,2)(m−mⱼ) − 4 Σⱼ binom(mⱼ,3) + 2m(m−1).

A triple of distinct bases has eight sheet sums if all three colors are different, six with exactly two equal colors, and four if all are equal. For three distinct positive odd shifts the subset sums are different: the only nontrivial three-way alternative would equate one shift with the sum of two, ruled out by parity. With exactly two equal shifts the only additional potential merging would be equality of the third shift and twice the repeated one, again impossible. A doubled base i with another base j must use both i sheets and has two choices at j. Different base multisets give different encoded values. One partial fiber changes all counts by O(m²).

Take two shifts, for example 1 and 3 with M=10, and color alternately in rank blocks whose successive lengths tend to infinity relative to the number of all preceding ranks. Write p for the first color's proportion. The support ratio satisfies

    R=1/2+(3/4)p(1−p)+O(1/m).

At the ends of successive blocks p alternates between values tending to zero and one, and it passes arbitrarily close to 1/2 at every transition. Hence limsup R=11/16 and liminf R=1/2, while both rich directions have zero lower relative endpoint frequencies. This example is unconditional by taking a sparse B₃ base such as powers of four. If a cubically dense B₃ base exists, the same bounded-modulus construction retains positive lower cubic growth. Since every B₃ base also has the uniform upper estimate B(N)=O(N^(1/3)) by elementary triple counting, each individual shift has zero lower cubic growth along its vanishing-frequency subsequence. At the endpoint 11/16 the union of the two low-endpoint sets still has positive lower cubic growth. This shows why strict inequality is necessary for the earlier one-direction detection statement.

## A one-bit encoding keeps every rank

For any set E for which the sums of different nonconstant three-multisets are already distinct, there is an increasing embedding t↦4t+χ(t), χ(t)∈{0,1}, with ordinary B₃ image. This applies directly to E=e(B) above. Each t has at most one nonconstant competitor for 3t. If there is one, draw an edge from t to its largest entry u. The equality says that t is the mean of three entries, so u>t. Each vertex has at most one outgoing edge. A finite undirected cycle would have two outgoing edges at its least vertex, an impossibility. The graph is a forest, including when E is infinite. In each component choose its least integer as root and let χ be parity of graph distance to that root. Every edge connects opposite bits.

Three tag bits sum to a number from zero through three. Division by four in an equality of tagged triple sums first recovers the equality of the old sums. A coincidence of two nonconstant old multisets implies identical multisets by hypothesis. Equal old diagonal sums have equal vertices. In a remaining equality 3t=u+v+w where u is the maximum, the all-equal tag sum 3χ(t) can equal χ(u)+χ(v)+χ(w) only if all three bits equal χ(t). The forest gives χ(u)≠χ(t). This rules out the last type of collision.

For finite varying palettes, all kₙ entries now survive in their original order; their new i-th value is at most 4MD i³+4·4^(r−1)+1. In one color use the identity for the first encoding (τ=0, M=1); the upper bound is 4D i³+1. The half-prefix deletion above remains an extraction of an actual subset of the original encoded integers. The bit encoding instead preserves every rank at a bounded change of scale. An exhaustive enumeration tests every subset of [0,17] directly against the hypothesis and computes the indicated embedding by descending finite order. Its [replay source](weak_diagonal_forest_check.js) and [counts](receipts/weak-diagonal-forest.json) are included separately.
