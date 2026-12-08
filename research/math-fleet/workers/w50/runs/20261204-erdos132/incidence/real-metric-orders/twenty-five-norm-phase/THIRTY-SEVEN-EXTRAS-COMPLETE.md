# The stable F25 grade through 37 extras

Let n≥5 be the number of distinct sites of a normalized planar chart at a conjugation-stable place above 5 with residue F25 and Frobenius conjugation. If the number s of distinct first residue digits satisfies n−s=37, two distinct positive Euclidean distances each occur at most n times. Combining this result with THIRTY-SIX-EXTRAS-COMPLETE.md gives the restricted result for every 0≤n−s≤37. The full Erdős problem and an end-to-end Lean proof remain outstanding.

Run `node stable-thirty-seven-summary.mjs` in this directory to replay the complete profile reduction. The finite conventional receipt is stable-thirty-seven-receipt.json. Arguments about fixed near-extremal palettes retain their stable-field, distinct-digit or fixed-length assumptions. The separate unrestricted theorem g(8)=19 enters only as a size bound.

At low support the 2,052 root profiles give 96 triples (2,124 placements, 301 preliminary survivors) and 268 five-root shapes (850,850 placements, 3,960 preliminary survivors). The physical catalogue reduces them to 45 distinct triples and one five-root shape. Singleton triples satisfy the all-order result. The five-root shape and the 24 eight-colour alternatives are settled in THIRTY-SEVEN-EIGHT-COLOUR-AND-SHELLS.md. The 35 nine-colour and fourteen higher-colour alternatives are covered in THIRTY-SEVEN-NESTED-AND-LINE-ROOTS.md.

At six, seven and eight digits the heavy-root grade accounts respectively for 175 / 5,780,814, 184 / 41,485,297, and 54 / 95,026,400 profiles / placements. Six placements of (1,1,1,5,10,25) remain in the first stratum alone. With n=43 these groups contain 355 inside pairs. The 25-site root needs at least nine hues and the eight ordinary hues need 352 pairs, leaving at most three diameter edges. Deleting one endpoint per such edge leaves 22 sites on eight physical hues, contradicting g(8)=19. On nine through thirteen digits, 331 heavy profiles include 33 requiring an explicit weighted-shell check. Their 142,848 weighted assignments give no feasible bank portfolio. Two and four supports continue to use the ordinary bichromatic maximum argument.

The 44 dense profiles account for 537,411,106,117 represented weight assignments. All 38 with at least four rhombi are excluded, as are both with at most two rhombi. The four remaining profiles, each with three, have the following counts.

| Support | Doubles | Triples | Represented | After conservative weighted screen | After earlier shape tests | After seven-hue tag tests |
|---:|---:|---:|---:|---:|---:|---:|
|17|0|14|650,080|13,937|0|0|
|18|0|14|5,299,920|201,759|0|0|
|19|0|14|19,651,320|49,220|68|0|
|18|2|13|37,099,440|10,336|0|0|

For the screen at support 17 the deficit is two. If both exemptions occur, each is a 120° triple; their possible bonuses over the all-triangle weighted evaluation are at most one per rhombus neighbor and two for their mutual edge, hence at most eight. If only one exemption occurs, an arbitrary three-site unmarked group gains at most one against each of the six possible neighboring triples, plus one extra for each of at most three rhombi. The screen therefore allows a nine-unit bonus. At support 18 with one exemption the bonus is at most four. With no exemptions only an edge between the two small groups can supply extra weight, at most one for two singletons and two for two short doubles. The calibrated two-colour and 49 bounds allow all possible unmarked-to-unmarked raw mass; the complete grade reruns the exact cases. NONMEDIAN-SEVEN-HUE-WITNESSES.md provides the final projection geometry, the three subset-count witnesses, and a fully numerical representative.

The 37-extra statement is specific to this normalized field chart and has been checkpointed as research, without a claim of a full solution or benchmark submission.
