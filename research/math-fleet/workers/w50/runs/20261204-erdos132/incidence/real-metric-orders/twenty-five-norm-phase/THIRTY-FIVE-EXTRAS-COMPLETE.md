# All profiles with 35 extras in the stable F25 field

Let n≥5 be the number of plane sites in a normalized chart at a conjugation-stable place above five with residue F25, on which conjugation acts by Frobenius. If n exceeds the number s of occupied first residue digits by 35, at least two distinct positive distances have multiplicity at most n. Alongside THIRTY-FOUR-EXTRAS-COMPLETE.md this gives the ordinary mathematical and finite-computation result for every 0≤n−s≤35. The unrestricted Erdős problem and end-to-end Lean formalization remain open.

Run `node stable-thirty-five-summary.mjs` from this directory. The finite receipt is stable-thirty-five-receipt.json. It uses the published unrestricted eight-distance upper bound g(8)=19 only as a size bound; the seven-to-nine-hue palette identifications in the underlying joins have their separate distinct-residue or fixed-length hypotheses.

The elementary root filter leaves 1,302 profiles. Every support with two or four digits has the two-colour diameter argument. For three digits, 71 profiles account for 1,560 weighted placements and 135 initial survivors; for five digits, 195 profiles account for 585,805 placements and 3,706 initial survivors. The physical palette grade reduces this to twenty-one triples and one five-digit profile. THIRTY-FIVE-LARGE-NESTED-DIGITS.md closes twelve triples by a second split of their 24–27-site digit. Each terminal case requires a full line populated by five large two- or three-distance children, and the local diameter and incidence budgets exclude them. THIRTY-FIVE-TWO-LARGE-ROOTS.md treats the nine remaining triples and the five-root (1,2,6,6,25) case. The two largest digits in the nine-colour cases need the exact stable field classification of 18–20 all-distinct sites with few diameter edges in FEW-DIAMETERS-NINE-COLOUR-PALETTES.md.

At six or more digits, THIRTY-FIVE-HEAVY-SHELLS.md covers all heavy roots, including 53 profiles on twelve and thirteen supports, and the remaining two-large intermediate families are included in THIRTY-FIVE-TWO-LARGE-ROOTS.md. The forty dense profiles account for 525,488,535,591 weighted placements. The earlier calibrated triangle/rhombus grade leaves five families. The sharper six-hue and nonmedian results exclude four of those directly:

|s|Double, triple, quadruple digits|Weighted placements|Before new incidence cuts|After all cuts|
|---:|---|---:|---:|---:|
|16|0,13,3|994560|15|0|
|17|0,13,3|9101120|3|0|
|18|0,13,3|37099440|292689|0|
|17|0,16,1|16252|2|0|
|17|2,12,3|59157280|3893|0|

SIX-HUE-RHOMBUS-THIN-COLOUR.md supplies a fixed true colour in every six-hue bank containing two short-edge rhombi. It has at most one incidence on each triangle/triangle and triangle/rhombus pair, at most two on a rhombus/rhombus pair, and bounded incidences on any digit opposite a marked endpoint. NONMEDIAN-TRIANGLE-TAG-BOUND.md uses the leading projections of congruent triangles to bound the mass of any crowded tag among six or more true colours. Both operate across a whole bank. For the last dense line they jointly leave one weighted placement. Its calibrated five-hue bank needs 53 occurrences at square 49, while the exact distance table shows its short doubles give at most 44 occurrences combined with all other digit pairs. CALIBRATED-FIVE-SHORT-SEGMENT.md lists the full pin check and remaining placement. The complete final replay for that profile returns (59157280,0).