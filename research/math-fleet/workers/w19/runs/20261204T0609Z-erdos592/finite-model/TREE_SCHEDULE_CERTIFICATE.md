# Compiling an arbitrary finite three-owner schedule

Erdős 592, worker w19. A physical tree has height three. Each leaf is marked for the first incident game, the second, or both. Every retained block and top child has a physical leaf. The entire tree may be empty. There is no bound on a nonempty tree's branching or total leaf count.

## What the certificate proves

W19TreeScheduleCertificate.triangle takes three such trees, a chronological list of owner/mask pairs, and a fixed-record game family. The two projections on A have the family's left record, the first and second projections on B have the right and left records respectively, and both projections on C have the right record. The static condition Ordered says that every requested leaf is physically next for its owner, both incident clock parities select that owner, and the list ends with all three owners initialized, the C turns active, and C's physical tree exhausted. A and B may still have physical leaves.

Under exactly these conditions, a winning fixed-record root game yields three actual vertices satisfying all three pair payoffs. W19TreeScheduleCertificate.acceptsSchedule produces an accepted event word for the existing W19ExactWord interpreter with exactly the specified owner/mask list. Neither theorem assumes that a single command or an entire word has already passed the interpreter's checks.

## How the static and executable descriptions agree

W19MaskedOwnerTree.parentReads proves that the tag of an internal node marks a reader exactly when a descendant child marks it. The projection deletes unread leaves and the resulting empty blocks and top children. The remaining table is positive. W19MaskedOwnerTree.projectedControl identifies the complete interspersed Architect-and-cut trace of each reader. Its projectedDigits and projectedCuts give the exact record and cut count.

W19PrunedGaps.projected verifies the maximum-crossing rule. Crossing into a new top child contributes height three, a new block contributes two, and a leaf contributes one. A reader retains the maximum since its previous selected leaf and resets on the next selection. With or without arbitrarily many skipped physical nodes, the emitted heights coincide with those of its pruned table. This scan includes an initial three for a reader's first leaf. Dropping that value gives the adjacent-leaf gaps.

W19MaskedRouteReplay.fresh and again justify the existing W19ExactEmissions.fire operation for any consistent route whose architect digits are next in the two full records. W19OwnerTraversal.firstFires and nextFires establish success for the depth-first commands of an arbitrary physical tree. Each move consumes the original physical leaf and preserves both projected record suffixes, including a reader that is inactive at that leaf.

The three-owner theorem applies this one-owner invariant in the original clock order and stops at the original terminal condition in W19ExactWord.closing. It uses the existing checker and its soundness theorem to obtain the mathematical triangle. A general existence proof for the necessary static schedule, or a reduction of arbitrary adaptive games to suitable fixed records, remains open.

The verified files, their compiler commands and their hashes are indexed in TREE_SCHEDULE_CERTIFICATE_VERIFIED.json. Each replay script uses the pinned native Lean 4.33.1 runtime. The worker's official Erdős 592 target remains in progress.
