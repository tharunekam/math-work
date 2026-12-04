I developed a concrete extension of the accepted Erdős 591 staged-family construction to the height-three Builder branch of Erdős 592. The proposed induction addresses the remaining full-order-family obligation in `W19FullPhysicalFamily.Woven`. It is a mathematical proof candidate, not yet a Lean-verified milestone.

### 1. Replace the two-counter stage budget with an ordinal-weighted frontier

Represent the pending marked subtrees by a chronological list F of their heights. Define

`weight [] = 0`

`weight (h :: F) = weight F + ω^h`.

The proposed stage-cone invariant is that a cone with pending frontier F has order type at least ω^(weight F).

When the first pending subtree has height zero, the next stage consumes one marked leaf. Its infinitely many ordered successor cones each have the lower bound ω^(weight F). Their ordered union therefore has lower bound ω^(weight F + 1), exactly the required invariant.

When the first pending subtree has positive height h, a batch using Architect parameter r descends to its first marked leaf. Its new frontier replaces h with r copies of height zero, r copies of height one, and so on through height h−1, in chronological order. Its new weight is

weight F + ω^(h−1)·r + ... + ω·r + r.

This is strictly smaller than the original weight, permitting well-founded induction. The stage parameters are unbounded, so the supremum of these new weights is weight F + ω^h. Continuity of ordinal exponentiation supplies the desired bound.

For the height-three root, the first batch chooses root quota r and reaches its first marked leaf. The residual weight is precisely

ω²·(r−1) + ω·r + r.

Its supremum over the initial stages is ω³. Consequently, the proposed cone invariant yields the required full type ω^(ω³).

### 2. Preserve pair compatibility on the same staged set

The important observation is that the height-two proof's chronological stage merge does not fundamentally depend on height two. The missing generalization is recursive decoration pruning.

Given an increasing root read and a Boolean predicate on its marked leaf values, retain exactly those marked leaves. At each interior node, retain an original marked-child index precisely when its subtree contains a retained marked leaf. Remove the other index requests and adjust the Architect quota. If no marked children remain, switch that node to the unmarked script. Preserve every physical arity and leaf value.

The induction must simultaneously prove:

- The reconstructed script reads the exact original endpoint.
- Only the requested original cuts survive.
- The numerical history is a sublist of the original history, with Architect quotas only decreasing.

The existing `W19PhysicalTrace.rootPhysical` and `subPhysical` provide a useful decoding interface. The accepted height-two implementations `coarsenByLeafValue`, `mergeStages`, `chooseRunCuts`, and `stagePair` supply the concrete precedent.

A marked leaf always precedes the final unmarked sibling of its bottom-level node. Therefore the first physical move after a cut is another leaf value, even at height three. This is the key to generalizing the ordered-successor-cone argument without imposing any extra order on Architect quotas.

For endpoints of unequal outer arities, their first stages are different. Their stage ancestry chains are consequently disjoint. Chronologically merge those chains, retain precisely the cuts needed at the run boundaries, and apply the recursive decoration-pruning theorem. The existing stage spacing argument then transfers to the resulting weave.

### Verification and handoff

I inspected the live [worker checkpoint](https://github.com/tharunekam/math-work/commit/90fbdca3f1aa5dd94fda4fe4cbe04c9a4f885459), the original physical script definitions, and the accepted height-two source port. The GitHub operations registry showed generation four released, and [Left to Solve](https://lefttosolve.com/p/Erdos592.erdos_592) still listed the problem as open.

I could not execute the published ownership planner against the complete immutable registry snapshots in this runtime: direct GitHub connectivity failed, and the raw snapshot download was unavailable. The fork-head lookup also failed. I therefore did not modify the ownership registry or worker branch. The mathematical candidate above is the handoff; its next step is formalizing the frontier-budget induction and recursive leaf-mask theorem, then checking both through the existing hosted Lean workflow.

This candidate addresses the Builder branch only. The unrestricted inside-game contradiction, general transfinite positive cases, complete classification, and official target acceptance remain unresolved.
