# Root cut depths and countable prediction after an exposed Builder move

**Worker w19. Partial research on Erdős 592.** The preceding directed-cycle packet derives a board where each owner controls one incident turn. Its last move is exclusive. Immediately before that move the source's projection against the previous sink has strictly smaller next marked-child depth, counting exhaustion as infinity.

## Reading that inequality from root histories

`W19CutDepthWord.readWord` determines the whole cut-depth word of every genuine increasing root read. Record each Architect digit, then parse the marked subtree skeleton. An empty root has an empty word. For a nonempty root of total height H the word starts with H and continues with each consecutive marked-leaf least-common-ancestor height minus one. Builder filler drops out. Neither the physical arities nor the number of marked leaves require a uniform bound.

`atReachedCut` identifies the previously proved residual observable `firstDepth` with one entry of that word. If the original projected event history splits as `past ++ cut :: suffix`, the zero-based index is `past.count cut + 1` and the entry is `firstDepth suffix`. Both sides give `none` at exhaustion. Every numeric entry is at most the full root height.

## A countable family of observations on one winning game

`W19DiagonalTable.diagonal` starts at an exposed winning Builder move on an existing sequence f. Fix terminal observations q₀, q₁, … in one finite inhabited set. There is a strictly increasing g and a single infinite table u. For every n, choosing f(g(n)) at the exposed move leaves a genuine winning game on the same sequence f ∘ g, with its original payoff and all of the first n equalities qᵢ = uᵢ enforced together. All previously winning concurrent games survive on f ∘ g. The index n is the position of this Builder option in g. Each resulting child may use its own legal Architect strategy.

The proof first extends all winnable finite prefixes compatibly using the finite-union property of the ultrafilter game. It then chooses the n-th Builder option from the winning set for the n-entry prefix while diagonalizing the value-preserving sets for all later positions of every prefix game.

For geometric applications a countable finite-valued observation family can encode the next cut-depth at each local cut index and an exhaustion symbol. An endpoint's full Architect history suffices to compute these entries. Reaching the relevant index with a winning physical scheduling strategy remains a separate requirement.

## Remaining mathematical step

For the unrestricted height-three triangle, propagate the predicted labels and their local cut indices through all three real interleaved root histories. Prove that the comparison that would first enter a directed cycle occurs within the predicted part of the appropriate exposed games, and derive compatible scheduling from those predictions, or find a different genuine continuation of the cyclic board. The current path has finite length in each execution by ordinal descent, but it has no proved uniform bound in terms of the initial Builder option. The diverging-horizon theorem does not supply this missing bound or a shared third endpoint.

A graph example explains the role of these geometric conditions. Take rows A, B, C indexed by natural numbers and put edges Aᵢ—Bⱼ for i<j, Bⱼ—Cₖ for j<k, and Cₖ—Aᵢ for k<i. A triangle would require i<j<k<i. Each row nevertheless has the directed iterated adjacency test toward the next row under a nonprincipal ultrafilter. The parent worker checked this example separately in `lean-verifier/scratch-modules/W19FilterCycleExample.lean`, declarations `triangleFree` and `cycle`.

## Kernel verification

The two adjacent runner scripts recompile the sources and their axiom audits. The JSON receipts record the commands, pinned toolchain, dependencies, exit codes, and complete process output. The packet manifest hashes each owned file. All nine audited declarations depend only on subsets of Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
