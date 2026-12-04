# Upper caps with an exact physical hole cost

This transfer needs the 33-column board and its four pentomino orientations as geometric inputs. It freely chooses the locations of all upper holes. It derives the minimum cap size and the complete five-hole interface family directly.

For 16 measured rows, a root F[j,b] is the set of possible two-column occupancies after j finalized columns with exactly b holes amongst the measured cells of those columns. Begin with the zero word at F[0,0]. At each row the full physical three-bit group outputs x,y,z. For incoming occupancy u,v require u and x to be disjoint, and v and y to be disjoint. Emit v|y and z on the new front. Charge one hole if the row is measured and u|x is zero. The two open protruding rows cost zero and still test every physical overlap.

Use F[16] for the west half and F[15] for the reflected east half. The remaining seam consists of columns 16 and 17. Reject overlaps in all 18 occupied rows. On each measured row, charge the number of seam cells left uncovered. Cost zero and cost one fronts are empty on both halves. At half costs (2,2), no pair of fronts can fill every seam cell disjointly, so any complete upper cap has at least five holes. The compressed binary witness for this conclusion is 36,151 bytes; its independent NFA verifier checks all 96 cost-layer inclusions and the full seam.

For total cost five, the only cases are (west 2, east 2, seam 1), (2,3,0), and (3,2,0). There are 7, 9, and 14 compatible endpoint pairs. From these pairs, traverse every physical predecessor of each column and retain the hole rows and the two overhang bits. This reverse computation reaches 253 distinct live half histories. Its 12 complete hole patterns and 598 labelled masks agree individually with the six northern catalogue patterns and their reflections, including every cell of both overhang rows. The catalogue participates only in the final independent equality check.

The weighted-three envelope contains all frontiers needed for this construction. It is 461,660 raw bytes and 346,542 compressed. The weighted-two envelope suffices for the unconditional lower bound. Both use a four-byte WCF1 magic, then the measured height, allowed half budget and node count as unsigned base-128 integers, followed by the same four-child DAG encoding as SPLIT.md. The final 17(B+1) integer node references specify F in column and exact-budget order. Both readers verify initial zero, ID bounds, levels and all physical one-column subset implications. The cost-seam enumeration checks the two terminal half frontiers. The mathematical projection of any full upper packing to these transfer states is being formalized separately.

    python budget_witness.py verify output/weighted-two.wcf.zlib output/new-two.json
    python budget_witness.py verify output/weighted-three.wcf.zlib output/new-three.json
    python budget_patterns.py ../direct-cap/result.json output/caps-and-masks.json output/weighted-three.wcf.zlib

To regenerate an envelope, replace verify with make-2 or make-3. The small native regeneration uses no precomputed physical masks, SAT proof or list of hole positions.
