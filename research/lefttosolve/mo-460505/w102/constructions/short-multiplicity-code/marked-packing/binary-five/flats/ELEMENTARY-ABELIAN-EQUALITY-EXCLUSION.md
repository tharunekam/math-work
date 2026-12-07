# Every elementary-abelian regular equality system is excluded

In the weight-12 pivot model, equality at squared weight 288 gives 32 other positive marks of weight three. Suppose the 72 nonpivot host quadrangles admit a regular elementary abelian group of order 32 on these marks. Write the group as F₂⁵, with xor for the group law. This assumption concerns the abstract incidence system. The proof applies to all ambient realizations, including ones in which the translations do not extend to ternary projectivities.

The [binary spread census](../ELEMENTARY-ABELIAN-32.md) produces exactly four isomorphism types for the labelled group. Their 72 blocks are cosets of nine pairwise disjoint binary two-spaces. A fixed standard set of holes in the nonzero difference vectors is {4,5,6,7}; it contains no triple a,b,a xor b. Two independent enumerations classify all 4,992 systems with these holes, and there are 1,085 hole sets. Class 3 is excluded by a six-dimensional rank-gluing certificate. The three other classes fail the conditions on the 729 hyperplanes of F₃⁷ missing the pivot.

## The 32 positive images form a cap

A pair with covered difference belongs to a quadrangle. Its projected line lies in the projected host plane, which contains exactly the four marks of that quadrangle. The four form a cap in that plane. Hence the line through the pair contains no third projected positive mark. The three differences of any triple of labels have form a,b,a xor b and cannot all be holes. Every triple therefore has noncollinear projected images.

Normalize a linear functional defining a hyperplane missing the pivot by setting its value on one representative of the pivot to 1. If X is the set of its vanishing positive marks, a fixed mark occurs in 243 of the 729 sets, a fixed pair in 81, and now every fixed triple in 27. These counts follow by solving independent equations over F₃ in the six free coordinates of the normalized functional. As in the [hyperplane incidence proof](../../cyclic-all/hyperplanes/HYPERPLANES-EXCLUDE-CYCLIC-EQUALITY.md), the size n of X is between 8 and 18, it contains exactly n−8 full quadrangles, and no block meets it in just three marks.

## The cubic count excludes classes 1 and 2

Expand (n−8)(n−12)(n−16) and sum over the 729 charts. The first three factorial moments are 32·243, 32·31·81 and 32·31·30·27. The resulting sum is −5,184. In both classes the complete candidate enumeration admits only sizes 8, 9, 10, 11, 12 and 16. Every one of those sizes makes the polynomial nonnegative, a contradiction.

## The remaining class fails an integral incidence inequality

For class 0 there are exactly 5,141 translation orbits of possible sets X satisfying the exact incidence conditions. Enumerate those sets and count three types of flags, in addition to the constant 1. Take the size of X; for each nonzero difference d, count labels g with g and g xor d in X; and for each binary two-space {0,a,b,a xor b}, count g with g, g xor a and g xor b in X. Across all 729 charts the respective sums for an individual size, difference and binary two-space are 32·243, 32·81 and 32·27.

The 24-element stabilizer of the labelled class groups equalities of the same type into 20 integral rows. This aggregation sums valid equalities and does not require the stabilizer to act on the ambient projective space. The resulting 350 different per-subset columns have a separating integer functional with 15 nonzero coefficients. Each admissible subset has value **at least 53**, but the prescribed total over all 729 charts is **−146,016**. The [explicit integer coefficients and row indices](class-0-functional.json) and [standard-library verifier](flat-functional.py) compute both signs directly. The functional is invariant under translating the input set, so one representative per orbit suffices.

Two structurally different C++ programs recover identical complete *coordinate sets* in all four classes. One uses Boolean three-of-four propagation; the other bisects the coordinate masks into 16 even and 16 odd labels. Run `python replay-binary-flats.py ../binary-partial-spreads.json` from this directory for the [complete independent check](independent-replay.log). The separate signed-character calculation additionally tests projectively equivariant models, but the exclusions above use no projective symmetry. The overall regular ternary model and unrestricted equality case remain open.
