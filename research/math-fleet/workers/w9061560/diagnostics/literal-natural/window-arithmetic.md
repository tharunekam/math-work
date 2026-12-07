# Filtering the fifteen blue-progression directions

For a subset $B$ of the 218 marked positions, encode its membership by the base-16 integer $E(B)=\sum_{i\in B}16^i$. For a direction $1\leq d\leq15$, put $G_d=\sum_{j=0}^{14}16^{jd}$. At every valid start $a\leq217-14d$, digit $a+14d$ of $E(B)G_d$ counts the blue positions in the progression starting at $a$. Indeed, its coefficient before carrying is the sum of the fifteen relevant membership bits. At every exponent that sum lies between 0 and 15, so base-16 multiplication introduces no cross-digit carry. The same description applies to a red set.

The gate tests whether a direction contains a progression with at least fourteen blue positions and zero red positions. For a four-bit digit, its top three bits are all one precisely at 14 and 15. The union of the four red digit bits tests positive red occupancy. The literal mask for each direction retains the valid starts.

This yields the same new red deductions up to a contradiction. On disjoint red and blue sets, if fourteen blue positions force a red point which is new, their whole progression originally contains no red point. Its direction passes the gate. If all fifteen positions are blue, the same condition passes, and the original deduction marks a blue point red. A hit on a position already red adds no information.

The Lean soundness proof accepts an arbitrary Boolean direction selector. Every newly marked red point is justified by the original `force15_sound` theorem for a direction backed by a value of `Fin 15`. The accumulator may stop as soon as a point is both colors. Thus a mistake in candidate selection can leave an unproved branch of the certificate, while every reported successful branch still requires its original kernel-checked justification.

The executable arithmetic test checks 218 single-position encodings and all 346,620 combinations of one position with one of the 1,590 valid progression windows, both for one occupied site and for one unoccupied site. The full certificate replay additionally exercises the live filtered states on the original dataset.
