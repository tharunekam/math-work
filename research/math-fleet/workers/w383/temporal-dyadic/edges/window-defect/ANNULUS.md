# A four-phase change inside the 89-pair boundary interval

The settled left-coordinate cell at offset j and physical age t occupies the integer site j−t. For every t ≥ 71,609, the adjacent pair at offsets 53,508 and 53,509 is simultaneously black precisely when t ≡ 8 modulo 16. Thus one physically specified product has temporal frequency 1/16. Its 16-phase Green transform has values 0xe1e1 and changes at every four-phase shift. This gives an individual source of the four-phase obstruction inside the interval between the two exact cuts.

Two more offsets have the same change at every four-phase shift. Their input and output words, in increasing absolute phase from the least significant bit, are

| Left offset | Physical pair word | Green response word |
|---:|---:|---:|
| 53,481 | 0x0135 | 0x7878 |
| 53,508 | 0x0100 | 0xe1e1 |
| 53,523 | 0x40c0 | 0xb4b4 |

The exact procedure evolves a row of width 53,562 from seed 1 through age 71,609 and verifies its return after 16 updates. Left causality and the exact unbounded-orbit prefix theorem in research PR #384 transport all subsequent samples to the unbounded single-seed trajectory. Here the term “single” refers to one black cell in an otherwise white initial row.

Across the 89 adjacent pairs at left offsets 53,452 through 53,540, the XOR of the responses has byte 0x3c. In phases 0, 1, 2 and 3, respectively, 39, 47, 35 and 49 individual pair responses change after adding four. The counts repeat with period four because each response repeats after eight phases. Of the 89 pairs, 83 have at least one such change, three change at every phase, and 88 physical input words have least period 16. The parity of all four counts is odd, as predicted by the XOR of the two boundary values. The accompanying checker calculates all 89 responses separately.

The finite computation is independently reproducible in Node or another JavaScript engine supporting BigInt. Lean certified the three individually specified physical witnesses against the previously accepted trajectory. Its four native axiom audits use only propositional extensionality and quotient soundness. A second Lean module checks all 89 physical input words, all response bytes, all four exact mismatch counts and their combined byte. Its four audits also use only propositional extensionality and quotient soundness. The phase census applies to these moving cells and their transforms. The frequency of the stationary center column remains open.
