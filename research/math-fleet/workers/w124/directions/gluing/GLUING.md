# Two external planes over a prescribed projection

Let a partial 2-(66,6,1) packing contain a 13-set X. Assume that every direction pair of X belongs to a six-block and that each six-block meets X in zero, one or three directions. The three-point intersections form an STS(13). Each secant block contains one and only one of its 26 lines.

Fix any two choices of representatives in the two-point fibres over X. Both choices can be made into external Steiner planes by choosing the rooted local STS(13) on each six-block **if and only if** their agreement set is closed under the projected Steiner triples. In particular, complementary choices always give two disjoint external planes. This sufficiency is about one prescribed projection at a time. Multiple distinct projections can constrain the same local plane.

Indeed, on any projected line the two prescribed triples differ in zero, one, two, or three coordinates. Distance one gives two different lines sharing two points and is impossible. This is exactly the failure of closure of the agreement set. For each of the other three distances the explicit local templates in templates.json exhibit a rooted STS(13) containing both prescribed lines. Permute the three directions to put shared coordinates first, then interchange the two representatives on any direction where the first sign is one. This produces the required local configuration for every ordered sign pair. The 26 secant blocks are different, so their templates may be chosen independently. The other blocks may use any rooted plane. Every pair of points in each proposed lift now lies on its prescribed internal line, which proves closure. The two-template criterion uses just one designated rooted plane per direction block.

The original local systems are from Vedran Krčadinac's [Steiner tables](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des). templates.py verifies the public table digest, all 78 pair incidences and all six root lines in each template. It constructs and checks all forty feasible ordered sign pairs. The other twenty-four have distance one.

## Complementary direction cuts

In a rooted local STS(13), split the six directions into two triples. There are twenty lines missing the root. Among the six within-half pairs of directions, each produces four ordinary point pairs, so the twenty lines account for 24 within-half pairs. A line with one direction on one side and two on the other contributes one such pair. A line lying entirely on either side contributes three. The two monochromatic direction triples therefore carry two lines between them. If the full 133-point geometry exists, each such line is in twelve external planes. For each complementary pair of direction triples in every block, the two weighted projection counts must be (0,24), (12,12) or (24,0). ProjectionCut.lean checks the double count and its three integral possibilities.

## Published directions

The new full enumeration in projections.cpp extends W08's anchored algorithm. It searches from the empty set, tries every allowed third point for each unresolved two-point block, and in the absence of such a block tries each unused direction in order. Saturated three-point blocks forbid other directions. No canonical seed or symmetry assumption is needed. On the three published direction designs it visits 2,782,692, 2,849,578 and 2,866,548 nodes and produces zero admissible projections. Thus none admits even one external Steiner plane under any choice of decorations. This strengthens the earlier obstruction for the pair of directions numbered 1 and 2.

## Reproduction

Run templates.py alongside rooted-input.des to regenerate the three local templates. Run lift.py on a text file of six-blocks labelled 1 through 66, using directions 1 through 13 for X. Its output includes all ambient triples, explicit external planes, pair coverage, and independent hull checks for all noncollinear triples in every listed plane. The materialized object can have uncovered pairs when the direction packing is incomplete.
