# The order-35 incidence classification

Session sess-20261210-0059-a615. This note explains the proof and its computational scope. A complete submission requires the independent stock verdict on the exact assembled file.

## What must be shown

The two parts each have 35 labels. Each label has three neighbors, a pair on one side has at most one common neighbor, and in the point graph any two distinct points have at most one common adjacent point. The bipartite incidence graph therefore has no nonbacktracking cycle of length below ten. We seek the three exact model tables in the parent reduction, allowing independent permutations and a swap of the parts. The proof does not require the prescribed first three columns.

Call two same-side vertices distant if no walk of length at most four joins them. A rooted tree has 1, 6 and 24 vertices at even distances through four. This leaves exactly four distant vertices per root. Write D and D' for the two distance relations, and B for incidence. The identity DB = BD' makes the entry E[x,z] count both the points on z distant from x and the lines through x distant from z.

## How the split works

A clique of five mutually distant vertices on either side is sufficient. The five disjoint neighborhoods determine groups on which the residual graph is a double cover of the Petersen graph. Classify the possible sections, parity constraints and mate relations, then use the explicit permutations to identify one of the three registered models. The positive part is in the ClassifierPetersen family and does not depend on the search code.

Assume no such five exists. When every E entry is at most one, a choice of two nondistant members of the four-set at a root produces a sequence of seven paths of length four. The adjacent endpoints run along two rails. Girth, local injectivity and the extra distance marks leave four overlap patterns. Permuting the point and line labels realizes exactly the four inputs rejected in SparseSeven.lean. binary_five then contradicts the assumption.

In the remaining case choose an entry at least two, possibly switching sides. If it equals three, no path of length at most five joins the two roots. If it equals two, there is exactly one length-five path. In the latter case the two radius-three trees share exactly the central edge. Normalize this path in both trees when present.

## Why 174 inputs suffice

The depth-three leaves meet by edges forming a matching. An edge joining leaves records a pair of their depth-two parents. No two recorded edges at one parent can end at sibling parents, since the two length-three connections and the two-step path between siblings would make an eight-cycle. Each row and column of this six-by-six matrix has at most two entries.

* For disjoint trees the fourth level needs 24 distinct vertices. Only 13 new labels remain, so the matching has size 11 or 12.
* With the central edge shared, omit the two central leaves from the count. The 11 remaining branches need 22 distinct vertices. Only 14 new labels remain. The parents already on the central edge do not participate in any additional match. The resulting matching has size 8, 9 or 10. The (1,1) entry is impossible by an eight-cycle through the central edge.

After parent permutations preserving siblings, with the central path fixed when required, and possible transposition, the domain splits into 9, 35, 3, 25 and 102 representatives, respectively ordered by matching sizes 12, 11, 10, 9 and 8. Order the two children at each parent by the opposing parent. Assign every further free leaf consecutively and extend the partial map to a permutation. This is the canonical input used by packedSeed. The comparison theorem all_twins checks all 174 pairs of 1,225-bit arrays against the concrete enumeration.

## What the replay checks

Each nonbinary input is a subgraph. A completion must contain the marked edges. The decision tree verifies the impossibility of branches using cubicity, short paths, permissible equal-row swaps, or the detection of a distant five-clique. Its semantic invariant and case coverage are established for arbitrary inputs before reduction of any closed Boolean certificate. The certificate-producing program is outside the trusted proof. Exact input tables and the terminal empty suffix are essential in the full coverage argument.

## Credits and provenance

The parent reduction credits the cage classification to O'Keefe and Wong (1980) and Wong (1983) and uses Brouwer's catalogue. The reduction and its parent were supplied by @animeinc and @lozeio. The early incidence lemmas and bitset primitives adapt Sean McLellan's smaller-order work (@Oceanswave, upstream PR 216508), via the inherited W878 sources. All new paired-tree arguments and replay files are under the H2 swarm branch.
