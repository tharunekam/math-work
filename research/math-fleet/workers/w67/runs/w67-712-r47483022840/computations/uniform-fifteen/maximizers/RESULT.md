# Direction assignments on all eight ordinary fifteen-vertex maxima

Each of the eight catalogued 275-edge ordinary skeletons on fifteen colours has maximum directed-pair count exactly 75. Every individual ordinary link graph has independence number five. Consequently an orientation with 75 arcs must select a maximum independent five-set in every row. Enumerating all such choices while excluding opposite directions gives 126, 28, 9, 28, 9, 65, 9 and 9 assignments on the fixed ordinary representatives. Their total is 283. All 865,980 four-position multiset tests on these assignments passed, and each has ordered uniform density 1875/3375=5/9.

Every one of the 283 assignments has indegree five at each point, the blank relation is an equivalence relation when reflexivized (three blocks of five), there is no chordless directed four-cycle, and the ordinary faces are exactly those of the corresponding Fon-der-Flaass complement. Thus the previously kernel-verified complete multipartite bound applies to each individual tensor at **all real nonnegative weights summing to one**. Each attains 5/9 at the given uniform weights.

Merge identical incoming-and-outgoing rows into twin classes, retaining their multiplicities. An exact backtracking test of directed adjacency in both directions and retained multiplicities gives 16 isomorphism classes. The numbers on twin quotients with 3, 6, 9, 12, 15 vertices are 1, 4, 6, 4, 1. Permutations within twin classes and every quotient automorphism are counted; orbit-stabilizer gives 680891463252 labelled tensors on fifteen vertices. Reversal of individual arcs or comparison using only the multiset of twin sizes is never used as an isomorphism test.

For a fifteen-colour maximizer the exact fourteen-colour bound forces E=275 by the deletion argument in ../RESULT.md. Consequently these sixteen classes exhaust all uniform fifteen-colour maximizers, with the ordinary census assumptions recorded there.

The fourteen-colour premise in the equality reduction has a complete native predecessor proof. Compare ../RESULT.md and ../../uniform-fourteen/ordinary220-generation/final.

The ordinary fifteen-vertex input is now also internally exhaustive: ../ordinary275-generation generates all permitted extensions from 286 complete fourteen-vertex bases and audits all twenty isomorphisms to the eight ordinary inputs. Thus the full equality classification uses native ordinary input coverage through fifteen.
