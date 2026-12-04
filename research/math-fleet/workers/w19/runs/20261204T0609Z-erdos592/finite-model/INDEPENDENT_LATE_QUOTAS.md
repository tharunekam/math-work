# A nonflat unbounded family with independent, late Architect choices

The obstruction to inference of flatness in NONFLAT_WINNING_GAME.md is not itself a triangle-free obstruction. The following stronger construction does not even require its numerical first-leaf rule. The three size parameters can be unrelated, arbitrarily large, and unavailable until a final marked block actually opens.

For each pair prescribe the marked shape family

    X(k) = [[4,2],[1,k+2]],   Y(k) = [[2],[k+6]].

The parameter k is local to that pair. Write u=k_AB≥0, v=k_AC≥0, w=k_BC≥4. There is no relative inequality on u,v,w and no common bound. If a common promised payoff requires k≥4 in all three games, the theorem applies automatically. More precisely the numerical lower bound is needed only on the BC view. The third right vertex does not need to predict u, and the first two do not need the other pair's parameter.

## A fixed prefix leaves only unit-height gaps

Use the usual masks F,S,T and owner notation A=(AB,AC), B=(AB,BC), C=(AC,BC). Play this fixed cut word:

    (AT BT CT)^2 AT (BS CS)^4 BS (CT BT AT)^5.

The clocks successively reach (5,5,4), (5,5,13), and (15,15,23). At the last state all three pairs are on their right turns, all active marked leaves of each owner are in its last marked block, and the last physical mark by each owner was shared T. The prescribed remaining gaps all have height 1. The remaining number of ordinary right/left pairs is

    a=u+1 for AB,   b=v+1 for AC,   c=w−3 for BC,

since the end clocks are (2u+17,2v+17,2w+17). Each is positive. The fixed prefix entered no foreign-dependent header: the exact child plans below determine everything needed.

## Odd-frontier suffix lemma

More generally suppose the current clocks (i,j,k) are odd and their endpoints (i+2a,j+2b,k+2c) have a,b,c≥1. The following universal inside finish word is legal:

    (CS BS)^(c−1) CT BT (AS CF)^(b−1) AT (BF AF)^(a−1).

The first loop advances BC only, with AB waiting at B and AC waiting at C. The state remains all odd. CT consumes the next AC and BC right cuts, then BT consumes AB's next right and BC's last left cut. Now AB and AC have even clocks and BC is terminal on C. The next loop runs AC alone; C is allowed by that terminal BC while A is allowed by even AB. AT consumes the final AC left and one AB left simultaneously. C can finish its two exhausted right decorations; AB remains on its right turn and the B/A-only loop completes it. The state reaches exactly the three prescribed endpoints. If all future geometry is a common height h and prior pending maxima do not exceed h, assigning h at each new physical gap closes every active required span with its exact target. In the concrete family h=1 with no pending discrepancy. The empty-loop cases a=1, b=1 or c=1 are included.

A key property is the *projection* of this word. A sees S^(b−1) T F^(a−1), B sees S^(c−1) T F^(a−1), C sees S^(c−1) T F^(b−1). Each depends only on the two incident quotas, regardless of how large the absent third quota is. The formula does not require any vertex to choose a future global index.

## Every physical marked header from local, present data

All root words are TT. Below, the lists are physical marked blocks, in preorder; each entry is the full leaf reader word in that block.

| Owner | First marked superblock | Second marked superblock |
| --- | --- | --- |
| A | T^4, T² | T, **T S^v T F^u** |
| B | T² S², S² | S, **T^5 S^(w−4) T F^u** |
| C | T² | **S⁴ T^5 S^(w−4) T F^v** |

Every non-bold header is fixed. A's last block has already disclosed first-projection quota u+2 and second-projection quota v+2. B's last block has u+6 and w+2. C's last block has v+6 and w+6. Hence the entire bold tag list is known before any index of its corresponding header is selected. Under a live restricted payoff promising the displayed skeletons, choosing actual independent Architect witnesses at an active pair of block openings is enough; the formulas make no choice about their still-hidden values beforehand. If another copy of a pair has already selected its growing quota, the later other-side quota agrees because the promised skeleton is the same pair's terminal property. This does not require equality among the three pairs.

The projected words give exactly all six original shapes. On A, both readers use the first two blocks and the next singleton; its last block's F/S counts are u+2,v+2. On B, F reads two initial leaves in the first block and u+6 in the final block; S reads 4,2 then 1,w+2. On C each view has two first-block leaves; the final-block counts are v+6,w+6. The finite schedule and the two-copy contour of every owner are therefore prescribed together.

For the explicitly defined G₀ policy, obtain u at the first shared B leaf and choose the first shared C leaf ≥4 (its value is v=w). The construction then yields an actual triangle as in NONFLAT_POLICY_TRIANGLE.md; the present formula removes its numerical order comparison. More generally it is the same ordinary actual-script realization for any three live edge games already promising these local skeleton families: allocate each header from the two present quotas, use sufficiently late common Builder values to preserve the actual active residuals, consume all intervening physical plain children, and carry out the indicated cuts. Under these exact promises no unbounded lookahead is required. For arbitrary other winning games no such common shape family has been shown; a complete formal replay proof in the full H3 game remains open.

The direct constructor in `independent_late_quotas.py` computes the marks from these local physical trees, assigns their induced LCA heights, and checks the fixed prefix/odd-frontier suffix against all clocks and projections. It uses no schedule search. Fixtures include minimal w=4, zero u or v, all parameter orderings, and (u,v,w)=(1050,17,995). These executable receipts support the implementation, not the full ordinal classification.
