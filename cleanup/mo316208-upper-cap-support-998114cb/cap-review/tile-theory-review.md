# Independent review of the restricted MO316208 tile obstructions

The two moment obstructions are valid for their stated tile families. Padding by one Q packet preserves a complete physical upper cap and closes the expanded library of three integer shapes. The finite-field character imposes additional restrictions on scales and midpoints of tiles. No argument here excludes a general four-bridge cap or supplies a complete physical example.

## Core moments, short rows, and Q4 counts

Enumerating the actually occupied high slots from the reflected bulk gives outgoing and incoming hole counts C−8 and C−9. At C=26 their first and second incoming-minus-outgoing moments are −13 and 363. Increasing C by one translates every old hole and adds zero separately to both shores. The difference in counts stays −1, the first moment decreases by 1, and the second changes by twice the previous first moment minus 1. This yields 13−C and −C²+26C+363.

For the core, define x and y by high outgoing minus incoming moments before the shift. The four tagged bridges contribute high tails 9,14 and high heads 6,10, with negative *pre-translation HH offsets* in an alternative core still treated as high. The core has equal high-tail and high-head counts. Subtracting it and removing the sink z from the outgoing shore therefore gives D1=13−C+x+z and D2=−C²+26C+363+y+2sx+z².

The normalized basic triple has signed half-spans T=(2,−3,−6), so its moment gains are −14k and −28pk. The standard odd quartet has signed spans (−3,5,9,45), giving gains 56k and 56Sk at doubled midpoint S. Both moments vanish modulo seven for every permitted signed scale. At the direct sink z=s+10 set δ=C−s. If D1=0 mod 7, then δ=x+23 mod 7. Substitution gives D2=y−x²−20x+532 mod 7.

| Core | x | y | D2 modulo 7 assuming D1=0 |
|---|---:|---:|---:|
| Original | 33 | 661 | 4 |
| 0 | 47 | 717 | 4 |
| 1 | 47 | 1165 | 4 |
| 2 | 119 | 2381 | 1 |
| 3 | 85 | 1701 | 0 |
| 4 | 75 | 1501 | 4 |
| 5 | −29 | −579 | 0 |

Thus the original and cores 0,1,2,4 at the direct sink cannot be filled solely by these two families at any width or translation. This argument allows any number of their scaled, shifted or reversed rows. A zero residue for cores 3 or 5 gives no positive existence conclusion. At C70,s0,z10 even one arbitrary odd quartet cannot be the only displacement source alongside basic triples, since zero total displacement mod 7 would also force the second moment to vanish.

A disjoint-halves enumeration using exact fractions recovered all neutral signed support patterns with |half-span|≤11. Ignoring the empty row, they are T and G=(1,−2,−3,−6), each up to reversal. Only one orientation per absolute half-span may be used, since both form a two-cycle. Neither family occurs with absolute half-spans bounded by 5. The minimal-span G row has displacement −20k and second gain −40pk.

For exactly one odd quartet and residual T/G tiles, the original core forces 3nT+4nG=C−22; each alternative eight-HH core forces C−23 on the right. Subtract the quartet gains from D1,D2 and reduce modulo 14 and 28 to obtain the reported scale and center-weighted congruences. Independent checking of all listed actual edges establishes the partial Q4 counts 3,2,2 at C70,90,150, respectively. Their scale and center sums obey both congruences and the combined partial graphs are acyclic with correct occupied slots. These are minimum counts at the partial-seed level. Adding H changes the moment equations, hence these particular G-count minima do not carry over to the expanded model.

## Padding and scope

Write F_C for all frozen edges (C+8j−a,C+8j−b), j≥0, and P_C for j=0. Then F_C=P_C disjoint union F_(C+8) as directed edge sets. At C≥26 every reflected endpoint is nonnegative; the packet has 16 distinct endpoints. Each of its eight tails becomes an additional free outgoing slot and each head an additional free incoming slot at the new width. Exactly restoring P_C to the cap leaves the ideal directed graph, the low bridges, the numerical high sink offset and all components unchanged. At doubled midpoint 2C−8 its half-spans are (6,−7,−14,21); at 2C−12 they are (1,−2,−3,−6). The two rational zero sums are independent.

Consequently P_C is exactly H(C−4,−1) plus G(C−6,+1), with H=(−6,7,14,−21). The expanded integer library T/G/H with a separately fixed odd quartet is closed under this extension. A complete old tiling may be carried along, and these two disjoint tiles appended. In the older T/G-only integer library the first group is a different irreducible shape, so this padding proof provides no closure theorem for that restricted library.

Port cuts depend on C. The new map equals a one-step strand spin: incoming up indices swap inside each pair and outgoing down indices rotate forward by one modulo three. An independent complete but deliberately nonneutral topology fixture verified the sign and all six successive rotations; all 30 archived six-port maps are closed under that spin. At fixed lower record the finite graph at (C+8,m) is the old graph at (C,m+1). The new m=7 uses old m=8, beyond the archived six base spins. Actual upgraded finite certificates still require direct checks or an applicable extension theorem. The finite base interval shifts upward eight places and any prefix gap still matters. In the reverse direction peeling requires all P_(C−8) edges present, the smaller width in-domain and the retained core/seed conditions. An unrestricted graph identity alone supplies no fixed-seed search exclusion.

## Order-eight character over F49

I used the different presentation F7[i] with i²=−1, where α=2+2i satisfies α²+3α+1=0 and has order eight. The Frobenius conjugate of α is α⁻¹. At a fixed integer midpoint p all contributions αᵖ(αʲ−α⁻ʲ) lie on αᵖiF7. Since α⁴=−1 and N(α)=1, contributions from a single center residue p mod 4 still have norm 0,1,2 or 4. Recomputing the pinned original direct slot deficit after the S=47 quartet gives R=5+2α for C≡6 mod 8 and R=1+2α for C≡2 mod 8, whenever the pins fit. Both have norm 6. The unit-scale basic triple does not change this value. The two Q-padding rows each have zero character, giving the period statement.

All remaining arcs must have integer midpoint for this conclusion, as in the selected exactly-four-crossing branch. At least two different p mod 4 classes then have nonzero aggregate gain. For the three-shape library the complete scale census modulo eight gives the following nonzero classes.

| Shape | Scales with nonzero character mod 8 |
|---|---|
| T | 2,3,5,6 |
| G | 2,6 |
| H | 2,6 |

Accordingly, at least two qualifying tiles occur at distinct center classes; their mere presence does not prove neutrality or cover the directed slots. For the three specified widths the tile-count equation makes nT even. The exact first- and center-weighted moment equations force an odd number of odd-scale T and an odd number of odd-scale T at odd centers. Thus the total number of even-scale T is odd and the number of odd-scale T at even centers is even. The H coefficient is 6 and does not affect these parity equations.

## Controls

check_tile_theory.py recomputed 48,457 admissible direct placements over C26..220, all seven pairs of core power sums, the exact short-row census, the partial Q4 graphs, the 195 packet compositions and six spin steps. check_tile_character.py independently evaluated the four center lines and all 24 shape/scale values in F7[i], checked the pinned residual slot values and recomputed the three count-parity results. The machine receipts are tile-theory-controls.json and tile-character-controls.json. All of these checks are arithmetic or graph fixtures; none ran a physical cap search.
