# A mixed right profile excluded at every length

Let X₀ = (1,2,3,2,1) and Y₀ = (3,1,1,1). For every finite word P over {1,2,3}, there is a legal physical schedule for the pair (P ++ X₀, P ++ Y₀). Hence no accepted physical trace of a triangle-free winning fixed-record game can have these two gap profiles. The right profile contains both a one and a three at every length.

## Physical construction

`W19SharedHeightGraft.certificate` starts with any physical certificate in which the first physical leaf at each of the three owners is read by both incident lanes. A new shared leaf can be inserted before the old first leaf in the same innermost block, in a separate first block of the same top group, or in a separate first top group. The old retained leaf then follows the new shared leaf at height one, two, or three, respectively. All later gap heights remain those of the old tree. The new leaf masks begin with one additional shared mark. Each added mark at A, B, and C gives a legal common round, and `W19OrderRebase.rebase` replays the old itinerary from opened cursors at the resulting even clock offset. Folding these operations over P realizes every requested crossing in order. The original source and header rules apply throughout.

`W19MixedSharedTail.certificate` uses the existing three shared-opening trees for X₀ and Y₀. `.triangle` gives the exact payoff triangle on the two assigned records. `.excludes` transfers this to actual left and right positive tables on the same accepted trace of a winning fixed-record pair with triangle-free payoff. `W19MixedTailResidual.witness` selects a trace on the original winning sequence, with the seven/six cut bounds, the earlier fixed-trace dichotomy, and this additional mixed-family exclusion simultaneously.

## Comparison with the previous four host tests

For every binary prefix P over {1,2}, `W19MixedTailResidual.outside` proves the old four-case analytic recognizer returns false. A potential pivot of height one or two cannot bound the left three, which lies after the first position and before the last. At the sole height-three pivot the forward right prefix includes a three while the last left height is one. Its reverse left suffix contains a two while the last left height is one. Both adjacent right heights at that pivot are one. Thus the new certificate covers all 2ⁿ distinct binary-prefix pairs of prefix length n, including arbitrarily many height-two crossings. The previously checked unit-prefix construction covers the all-ones special case.

With |P|=1 the new family reaches the current seven/six boundary. With longer prefixes it reaches larger cut counts. A uniform eight/seven bound would require all remaining pairs at the seven/six boundary. The previous seven-cut exploratory inventory reports 177,147 profile pairs there, with 7,658 outside the old four host tests. The uniform eight/seven bound remains open in Lean.
