# Sharp temporal flip transfer at western distances three and six

Let F_i count the changes at site i in any interval of N updates. All genuine Rule 30 orbits on the integer line satisfy

    F_(z−3) ≤ 3 F_z + 4,
    F_(z−6) ≤ 5 F_z + 8.

The leading factors and additive constants are each optimal. These finite statements quantify how variation a few cells to the west constrains the center. They apply to the registered singleton orbit without a probabilistic assumption. A positive lower density of flips at either western site would give positive lower frequencies of both center colors. The singleton's density 1/2 remains open.

For k=3 or 6, record the k+2 bits from z−k through z+1, with the westernmost bit in the least significant position. The table P in `flip-certificates.json` satisfies

    westFlip + P(row) ≤ factor · centerFlip + P(next row)

for every recorded state and both possible values of each exterior bit. The checker computes each next bit from the local update. Summing the inequality over time leaves only P(final)−P(initial), which is at most 4 or 8. This proves the bounds for arbitrary starting times and rows. The local computation need only check 128 and 1,024 cases.

To verify the leading factors, take the time words of the center and eastern neighbor, with time zero at the least significant bit. The initial pairs are (6,51) at time period 6 and (543,970) at time period 10. Applying (b,e) ↦ (rotateRight(b) XOR (b OR e), b) reconstructs the next western column. The two pairs return after 84 and 155 columns. The checker separately verifies the Rule 30 updates everywhere on these two spacetime tori. The first produces six western flips and two central flips per temporal period; the second produces ten and two. Repeating each period proves that a smaller factor cannot be rescued by any fixed endpoint term.

The endpoint examples are finite-support initial rows. For k=3 put black cells at −4 and 4: over four updates z=0 stays white and z−3 flips four times. For k=6 put black cells at −13, −7 and 7: over eight updates z=0 stays white and z−6 flips eight times. No other initial cells are black. The checker evolves these two rows as finite sets of integer sites, independently of the strip tables.

Run `node check-flip-transfer.mjs` in this directory. The JSON tables and actual configurations constitute an exact finite proof. The separate Lean integration records its own compiler verdict when available.
