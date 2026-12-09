# Seven circular pins in a sixteen-site eight-distance subconfiguration

Suppose a nineteen-point planar set has at most nine positive distances and at most one distance occurring on at most nineteen unordered pairs. Every sixteen-point subset with at most eight distances contains at most **six** points on any circle.

Two previous reductions apply to the whole nineteen-site set. Ten concyclic sites contradict the one-rare hypothesis by the ten-circle theorem in nineteen-nine/ten-concyclic-complete.md. Eight sites determining at most six distances also contradict it, by the fixed and moving octad classifications in certificates/eight-core-nine. The latter implication uses the external catalogue of planar six-distance octads. These two geometric exclusions are the only ambient inputs below.

Mark a circle carrying at least seven sites of the sixteen-point subset. If it carries nine, the existing theorem nine-concyclic-at-thirteen.md puts the entire subset on the circle or at its center. This would give at least fifteen concyclic points. It remains to treat exactly eight or exactly seven marks on this circle, allowing the center if its presence is consistent with the octad restriction.

## Exactly eight

At least seven positive distances occur among the eight pins. For eight old chords, the eleven variable angular charts have no noncentral off-circle site beyond their covered finite-order specializations. For seven old chords, the circular arithmetic progression reduces to a finite regular host when there is any off-circle site. The remaining variable charts have total population at most eleven, using eight-circular-seven-chords.md. Its one six-chord two-square model is already an excluded octad.

All eight-mark finite hosts of order at most thirteen give at most six old chords, so it suffices to revisit orders 14 through 18 and the five exceptional orbits of orders 19 and 20. In the first five orders, at each split prime omit every other host vertex. A true off-circle site cannot reduce to a host vertex, since at least six old spokes identify its distances at three noncollinear host pins. Full host chord residues are distinct. Retain the center. In the entire residue plane each choice of the possible fresh value then admits at most the indicated number of extra candidates, even before checking distances between them.

| Host order | Marked dihedral orbits with seven or eight chords | Largest candidate bank including the possible center |
| ---: | ---: | ---: |
| 14 | 126 | 1 |
| 15 | 232 | 2 |
| 16 | 438 | 1 |
| 17 | 750 | 1 |
| 18 | 94 | 2 |

The five exceptional orbits at orders 19 and 20 have no compatible noncentral nonhost point in the previous eight-angular-charts.json. This closes the eight-mark case.

## Exactly seven

The 380 finite seven-mark shapes and 46 moving families are those of seven-angular-charts.md.

* Among the 328 finite regular shapes having at least seven old chords, the split-prime census admits at most three noncentral off-circle points. The numbers of shapes with maximum zero, one, two and three are respectively 161, 128, 33 and 6. Three matched old chords determine the observer, and the previous intersection-of-old-pin-sets proof ensures injectivity in these primes. The forty shapes having six old chords admit at most four noncentral off-circle points by their existing large-prime classification. Neither category can fill sixteen slots.
* In each of the twelve remaining finite shapes the seven marks have at most five old chords. Their center is impossible, since adjoining it gives at most six distances on eight sites. Consequently a sixteen-site configuration would need nine noncentral off-circle sites. The calibrated and uncalibrated arguments in seven-low-regular-hosts.md exclude exactly this population. For instance the heptagon has at most three calibrated observers, so it would require six uncalibrated sites on one scaled heptagon. Seven pins on the octagon would require at least five on one scaled octagon. Both possibilities are ruled out by their full scaled-chord tests.
* Thirty of the moving families have eight old chords and total-population bound nine. Fourteen have seven old chords and bound eleven. In the remaining two families, with six old chords, adjoin one candidate at a time to the seven pins. Every resulting octad has at least seven colors. The exact root-stratum grader enforces that test on each candidate before exploring the whole set of at most eight colors. The full center remains a candidate where it passes. At a degree drop the polynomial label equality tests split the stratum by gcd, so a genuinely new eighth-site color cannot be lost by using a generic parameter value.

| Moving family | Parameter strata | Off-axis coordinate records | Axial coordinate records | Upper bound for total sites |
| --- | ---: | ---: | ---: | ---: |
| Seven-term circular progression | 235 | 0 | 459 | 15 |
| One full and one punctured square | 104 | 48 | 688 | 13 |

A stratum with fewer than eight noncentral candidates needs no further equality tests to exclude sixteen points. Every other stratum is evaluated exactly. The progression's bound of fifteen is sufficient for the stated theorem, including where its count bounds are conservative.

Replay with Node.js on verify_sixteen_seven_circle.js. The file sixteen-seven-circle-receipt.json identifies every high-chord finite shape, its chosen split prime, and both moving root histograms. This is an ordinary mathematical implication using exact calculations and the indicated preceding reductions. The full unrestricted Erdős theorem remains open.
