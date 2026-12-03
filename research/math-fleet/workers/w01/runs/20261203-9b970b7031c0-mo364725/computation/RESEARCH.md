# Integral extensions of acyclic simplicial complexes

The exact conjecture remains unresolved. These computations concern the registered statement `mo-364725` on finite simplicial complexes with integral reduced homology.

## A sufficient condition in every dimension

Suppose there is a vertex v such that every codimension-one face avoiding v lies in at most two top-dimensional faces of X. Then X has an integral-acyclic extension on the same vertices, in the same dimension, with its entire codimension-one skeleton.

To see this, let n be the dimension and take the boundary matrix of the n-faces of X. Retain only rows indexed by faces avoiding v. This is a coordinate system for the cycle lattice of the complete (n−1)-skeleton. The boundary of the cone on each face avoiding v gives the corresponding signed unit vector. A cycle supported on faces containing v vanishes, by evaluating its boundary on each face with v omitted.

Integral acyclicity gives injectivity of the top boundary modulo two. Indeed a mod-two cycle lifts to an integral chain c with boundary 2b. Fill the integral cycle b by an integral top chain u. Then c−2u is an integral top cycle and vanishes. Projecting its boundary to the coordinates avoiding v preserves injectivity over the field as well. For any nonempty subset of top columns, their sum modulo two therefore has a nonzero row. The incidence bound makes this a singleton row among those columns. Repeatedly remove its column, obtaining a triangular square minor of determinant ±1. Adjoining the cone facets for all remaining coordinates completes an integral basis of the cycle lattice. The complete lower skeleton contributes no lower homology. The constructed complex is integral-acyclic. This applies to pseudomanifolds of arbitrary dimension.

## Finite candidate checks

| Acyclic candidate | Exact finding | Reproduction |
|---|---|---|
| Join of a six-vertex real projective plane and a thirteen-vertex simplicial Moore space M(Z/3,1) | The existing 270 five-dimensional facets have a unit minor in the cone coordinates for vertex 0. There are 135 initially fixed rows, a signed tree with 134 rows, and a residual row evaluating to +1. The remaining cone facets give an explicit extension. | `python join_moore.py` |
| Double face-poset mapping cylinder of the quotient maps M(Z/2,1) ← M(Z/6,1) → M(Z/3,1) | The two maps induce the Chinese-remainder isomorphism in first homology. The 285-vertex complex is acyclic and its 1,734 top boundary columns admit a unit minor. The signed forest uses 1,729 rows, with a further five signed units. Its two-skeleton has a torsion-free spanning tree. | `python double_cylinder.py` |
| Explicit sphere filling the two-Moore complex of Duval–Klivans–Martin | Three bigons and two triangular disks map to the two Moore filling disks. Their fundamental cycle gives the primitive relation (3,−2). The 455-vertex mapping cone has 2,934 tetrahedra and a unit top minor, using 2,910 signed forest rows and 24 unit rows. This filling admits an integral two-tree. | `python filled_moore.py` |

For the last two constructions, the simplicial maps preserve the cardinality of every face and are onto. Every maximal chain in the non-Hausdorff mapping-cylinder face poset therefore consists of a source flag ending at a face s, followed by a target flag starting at its image f(s). Any gap before, within, or after these flags can be filled in a pure two-dimensional face poset. Chains wholly in the target can be extended from the source by surjectivity. Thus all maximal chains give the tetrahedra enumerated by the scripts. The inclusion of the target is a homotopy equivalence by the order-preserving retraction carrying each source face to its image, pointwise comparable to the identity. All certificate checks use integer incidences.

## Bounded searches

A random basis-exchange search sampled 8,800 torsion-free two-trees and elementary tetrahedral extensions on seven to twenty vertices. In 169 samples, elementary expansion stopped with some triangles absent. Direct integral row elimination found a unit completion for every stalled sample. The logs record the two seeds and the distribution of remaining triangles.

A separate search completed the graph of the two-Moore example using elementary edge-and-triangle additions. It then tried elementary triangle-and-tetrahedron additions while pruning branches whenever a unit two-tree was found. Across 60 trials it took 4,618 expansions and pruned 6,429 tested branches. None produced an additional tetrahedron realizing the primitive original second-homology class while retaining the obstruction in the explored branch. The search was bounded and heuristic.

The historical two-Moore example itself has first homology zero and second homology Z. The published failure of a torsion-minimal spanning tree therefore does not supply an acyclic counterexample. The original mathematical reference is Duval, Klivans and Martin, *Critical Groups of Simplicial Complexes*, section 4.
