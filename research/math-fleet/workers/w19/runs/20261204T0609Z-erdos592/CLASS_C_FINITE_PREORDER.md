# Two physical projections of a shared tree at arbitrary finite height

The theorem `W19OmegaDeepScene.shared_scene` proves a finite-height successor construction for the positive γ = ω lane of Erdős 592. For every finite logical tree of positive height, every increasing reservoir enumeration and every initial clock, it constructs one physical owner before either opponent's marking predicate is specified. Each marking is a predicate on logical leaf identities. The two predicates may overlap or be empty. The construction also accommodates empty logical child lists.

For any pair of predicates, the theorem gives three proper vertices of the canonical limit carrier in successive rows. All three physical supports are pairwise disjoint. At each successor node of the owner, the projection against either partner consists of the physical indices of children containing at least one globally retained terminal, together with the final physical child index. The physical final child is outside both retained subtrees. The unions of the two projected labels are strictly separated throughout the entire actual preorder traversal, including every filler node and terminal.

## Why arbitrary finite height works

At an internal logical node whose child list has length d and whose initial clock is s, logical child i gets physical index f(3(s+i+1)). The final physical child has index f(3(s+d+1)). Every integer position up to that final index is an actual child. An unused physical position receives a full filler subtree of the required remaining height. Recursive rendering starts after the header and visits all children from left to right. A filler subtree consumes clock time just as an occupied subtree does. Thus every label under an earlier child precedes every label under a later child regardless of their physical sizes.

Each physical terminal stores one clock time and an optional original leaf identity. Only the original leaves have an identity. The child-slot theorem recovers those logical positions whose descendant identities meet a given predicate. For distinct occurrences that should be marked differently, assign distinct logical leaf identities, for example their addresses.

An owner terminal at time i gets the natural f(3i). The two opponents use f(3i+1) and f(3i+2) at their chosen times. The owner has a genuine final spare terminal, and each opponent also receives a terminal after every owner terminal. With these boundary conditions, the proof identifies the selected terminals exactly with the last owner terminals of nonfinal runs in each global two-vertex merge. Ancestor membership is then computed directly from all physical leaves below each actual child.

## Checked modules

| Module | Declarations | Result |
|---|---:|---|
| W19OmegaDeepTree | 11 | Existence of a marking-independent physical tree with prescribed slots |
| W19OmegaDeepAncestors | 8 | Exact ancestor membership and common unused last child |
| W19OmegaDeepPreorder | 7 | Strict separation of both projected labels in actual preorder |
| W19OmegaDeepTape | 8 | Strict terminal order, unique timestamps and a spare final terminal |
| W19OmegaDeepCuts | 10 | Actual global cuts, proper opponents and pairwise disjoint supports |
| W19OmegaDeepScene | 5 | Combined arbitrary finite-height realization on the canonical carrier |

All 49 declaration audits passed using Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. All source builds exited zero with empty output and the axiom reports contain only the permitted standard axioms. The accompanying manifest records per-module hashes, commands and receipts.

## What remains at the first limit

This theorem realizes two given projections on the owner side. The logical tree is finite and fixed before the markings. The proof does not provide a causal strategy against arbitrary moves, prescribe the projected labels on the partner sides, or decide the third pair's payoff. A graph-coloring argument still has to find a full-order independent copy or a triangle. Proving positivity at α = ω^(ω^ω), general ClassC and the original Erdős 592 target remains open in this worker.

For the limit root, a physical node may have several real children while only one lies in the retained subtree. Consequently, the limit-root splitting levels must be determined from the predicate-specific children with retained descendants. The statistic counting all physical branches in the earlier unary construction cannot be used directly on these padded trees. The theorem `W19OmegaDeepAncestors.positions_iff` describes the exact predicate-specific positions at any certified node. The source's definitions appear in Schipperus's discussion of successor labels, retained subtrees and good partitions. [Schipperus manuscript](https://users.math.cas.cz/~jech/library/schipperus/countable.tex)
