# Shared successor labels at the first limit of Erdős 592

Six Lean modules prove a two-level realization result for the positive core γ = ω and locate a specific failure of the previous full-height padding. The Ramsey target at this core is α = ω^(ω^ω). Its positivity remains open in this worker.

## The physical condition

Schipperus retains the last terminal in each nonfinal class of a physical owner. An immediate child belongs to the retained subtree when a retained terminal lies below it. At a successor node with children indexed 0 through c, the pair label consists of the indices of these children together with c. A good partition requires the last child to lie outside the retained subtree. Every element of the label of an earlier node must also precede every element of the label of a later node in the tree's lexicographic traversal. These conditions concern the actual child numbers and the actual globally interleaved vertex leaves. [Schipperus manuscript, definitions of the retained subtree and good partitions](https://users.math.cas.cz/~jech/library/schipperus/countable.tex)

## A single tree with two projections

Choose an increasing enumeration f of an infinite reservoir. The owner uses points f(3i) at terminal times i. The first opponent can put f(3i+1) after a chosen terminal and the second may independently put f(3i+2) there. For any subset of owner times, if each marked terminal has at least one later owner terminal, the actual nonfinal run ends are exactly the marked points. This remains true when any number of filler subtrees intervene. Each opponent also receives a point beyond every owner terminal. These tails make both opponent words nonempty and preserve every earlier owner cut.

The owner is a proper height-two nested word. Choose any finite logical root width and any finite logical width for each physical child. The construction allocates increasing physical indices for logical slots at the root and inside every child. Each physical node ends at its own allocated final index. All indices up to and including that index are actual children, so nodes inserted to fill unused indices still have real terminal descendants.

For an opponent P, let P(j) be its set of selected logical slots at child j. The physical root label comprises its last index and precisely the allocated children j for which P(j) is nonempty. The label inside an allocated child j comprises its last index and exactly the physical positions corresponding to P(j). An unallocated child's label has only its last index. Neither opponent retains any last child. The same owner word is used for every bounded family P, including two different choices simultaneously. The owner and the two opponents have pairwise disjoint physical supports.

The root maximum precedes every child label. Each child maximum precedes its own leaves, and every leaf of an earlier child precedes all labels of a later child. Physical leaves strictly increase inside each child. The inequalities even hold when the earlier and later labels come from different opponents. If the initial clock lies past the index reserved for a previous limit root, all root labels in the new construction lie strictly after that earlier cap. This is a placement statement for a newly constructed finite scene. The construction does not by itself embed that scene as a subtree of an earlier normalized vertex.

## A precise obstruction to lifting the earlier full copy

Every row produced by W19OmegaBands.bandCopy ends in an outer finite successor node with exactly one child. The last ladder step is forced to be unary because the highest designated source branching level is strictly below the new physical height. As a result, if any owner terminal is retained relative to any opponent, the unique child of this outer finite successor node contains a retained terminal. The last-child rule therefore fails at that node. W19OmegaUnaryObstruction.band_violates_last proves this statement for every input row and every opponent having at least one nonfinal owner-run end. The earlier full-copy proofs of order preservation, sparsity and the reserved limit-root band still apply as stated.

## Native verification

| Module | Audited declarations | Main fact |
|---|---:|---|
| W19OmegaSuccessorLabels | 9 | Two projected labels at one actual successor node |
| W19OmegaGlobalCuts | 5 | Arbitrary actual nonfinal cuts on a shared terminal clock |
| W19OmegaChildSchedule | 15 | One preorder clock through all real and filler children |
| W19OmegaTwoSuccessors | 11 | Actual root and child labels recovered from retained descendant leaves |
| W19OmegaSuccessorScene | 14 | Three proper physical vertices, disjoint supports and strict preorder bounds |
| W19OmegaUnaryObstruction | 4 | Every nontrivial bandCopy partition fails the outer last-child rule |

The 58 declaration audits used Lean 4.33.1 at compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, with Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. All six source builds exited zero with empty output. All printed declarations use only the permitted standard axioms. The manifest gives the hashes and reproduction commands.

## Remaining obligation

The finite repair treats two successive layers of one owner against two partner profiles chosen in advance. A positive proof must let the player choose those labels causally, on shared physical vertices at unbounded finite heights under the first limit. It must control the opposite ends of both pair games, the third pair and the resulting graph colors. A proposed arbitrary-height extension must recursively supply an unretained final physical child even at each level which has a single live child in the retained subtree. Tracking only physical forking heights would misidentify the limit-root splitting labels in that extension. The limit root must instead be computed from children that actually contain retained terminals in the relevant projection.
