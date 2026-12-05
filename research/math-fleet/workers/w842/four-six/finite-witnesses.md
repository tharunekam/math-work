# Finite witnesses for the 432 candidate palette sizes

Every pair (c,m) with c>m is covered numerically by one of the following
constructions. Choose between the one-color and two-color tail lifts for the
four/six block construction. Its finite failures are exactly 43,828 pairs.
All 43,828 have independent finite-graph witnesses. The full data, including
replay and a separate compression, are at math-work commit
c30cba23319c97d18b905d5af30033fc2d08e3e6 in
research/erickson-upper/two-block-residuals.

For an efficient proof, 77 targets use the previously assembled graph theorem.
The target m=16 uses monochrome triples, four-vertex XOR blocks, six-vertex XOR
blocks, and five small homogeneous colorings. The remaining 31,046 exceptional
pairs use 1,583 homogeneous graphs. The five small complements and the elementary
3/4/6-block tail are sourced from commit f9afb1ac39c897342dc38b78210052e938beca2f.

In particular, mono3-hard31.json gives a separate reconstruction of 31 examples
that would otherwise need another graph family. For each component size
1, 3, 4, or 6, all vertex subsets were enumerated from the edges. On joining
states (t,z) and (u,v), the new state is (t+u,z+v+tu). Across the 31 graphs,
12,218 final states were checked, none with 14 internal colors. All full vertex
sets have c−2 internal colors. At c=3149, one block of each of sizes 3,4,6
and 67 singletons gives 80 vertices and 3,147 internal colors.

The Indexed modules let each graph carry its own predicate describing the
number of colors on an induced subset of any size. FourSixGraph and
ThreeFourSixGraph construct those graphs and derive the infinite tail lift.
Frozen research modules are provided for full Mathlib checking. The original
77-target check is run 47559210189. This checkpoint asserts neither its
outcome nor a kernel verdict for the new 432-target result. Earlier work on the
specified triangular families (including m=16) and on homogeneous finite
colorings is due to @ordinarybob.
