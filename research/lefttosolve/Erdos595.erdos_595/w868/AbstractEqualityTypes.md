# Abstract isomorphism types at equality

There are **329** inclusion-minimal nonfolding triple systems on 29 labels up to arbitrary permutations of the labels. Each has exactly 19 triples and has a unique ambient host up to graph isomorphism after discarding vertices outside the used edges. This refines the fixed-representative count of 937. [Equality classification](EqualityHosts.md)

The first checker takes each of the 937 minimal face sets and builds its incidence graph, distinguishing its 29 labels from its 19 faces. It refines the ordered partition by neighbour counts into every cell. Whenever labels are still tied, it individualizes every possible label in a smallest tied cell and repeats. Once the labels are distinguished it sorts the triples within the current label order. Taking the least triple list over all such choices gives a canonical form. Every partition decision is invariant under simultaneous relabelling, and equality of two final forms gives an explicit relabelling of their triples. There are 329 distinct final forms. Every form occurs in exactly one of the ten ambient hosts. [Canonicalizer](canonical_face_systems.cpp) · [Canonical representatives and their hosts](abstract-equality-types.txt.gz)

## Independent reconstruction from the binary cycle space

For an equality family, the triangle rows span the entire cycle space of its connected host. A permutation preserving the required triples consequently preserves the binary cycle space and its orthogonal complement, the cut space. The latter is spanned by the incidence vectors of the vertex stars. A minimal nonempty support in it is a bond.

For these ten hosts the following intrinsic test recovers exactly the eleven individual vertex stars. Delete the candidate bond. On the remaining edges, join two edges in an equivalence relation whenever they lie in the support of the same *simple circuit*, meaning a minimal nonempty cycle vector of the restriction. Retain the bond if this relation has just one class. This property depends solely on the cycle space. The test can equivalently use the fundamental circuits of an arbitrary spanning forest of the remaining graph. These circuits are simple, and their spans produce the entire cycle space. A simple circuit cannot meet two of the resulting equivalence classes because its vector would then split as the sum of two smaller, disjoint nonempty cycle vectors.

For each graph the second program computes all 1,023 nonzero cuts, selects the inclusion-minimal ones, and verifies that the retained supports are exactly the original stars. Every edge belongs to its two endpoint stars. Any isomorphism between the abstract equality families therefore comes from an isomorphism of their ambient graphs. The ten ambient graphs are pairwise nonisomorphic. Within each, the program lists all adjacency-preserving vertex permutations and counts the orbits of the minimal triangle families. These orbit counts again sum to 329. [Star and orbit verifier](verify_equality_types.py)

| Ambient graph in the supplied graph6 order among the ten nonfolding hosts | Number of automorphisms | Minimal triangle families up to label isomorphism |
|---:|---:|---:|
| 1 | 4 | 175 |
| 2 | 2 | 10 |
| 3 | 2 | 9 |
| 4 | 2 | 9 |
| 5 | 4 | 5 |
| 6 | 2 | 7 |
| 7 | 1 | 14 |
| 8 | 2 | 9 |
| 9 | 2 | 77 |
| 10 | 1 | 14 |

Every one of the 329 simplicial complexes collapses to a tree. The verifier repeatedly chooses triangles containing an edge with no other surviving incident triangle. Such a triangle and its free edge form an elementary collapse. It checks that no triangle remains in every representative. The resulting connected graph has eleven vertices and 29−19 = 10 edges, hence is a tree. [Execution receipt](abstract-equality-receipt.json)
