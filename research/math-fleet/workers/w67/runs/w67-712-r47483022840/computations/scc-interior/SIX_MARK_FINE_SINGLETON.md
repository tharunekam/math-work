# Fine-region six-mark orbit with an unmarked singleton signature

Assume A≤63/16 in the six-mark stationary problem. FIVE_MARK_REGION.md applies with the same finite-rank and weight hypotheses, giving B>19/10, Z>23/50 and Z_A<Z/2. Under these conditions the orbit with unmarked B signature a singleton cannot satisfy A>18/5. The three-by-six frontier already requires A>18/5, so this orbit cannot occur under the stated A cap.

The 32 binary prefixes cover every branch decision at the first five levels of the exact six_mark_fine_star.mjs evaluator in SIX_MARK_THREE_ORBITS.md. A terminal reached before level five is repeated over all longer prefixes and counted just once in the reconstructed tree. The merged tree contains 722957 nodes and 361479 excluded leaves, with depth 42. The unmarked-singleton coarse bound A≤63/16 is an independent prerequisite. Run `node verify_six_mark_fine_singleton.mjs` with the source and receipt supplied here.
