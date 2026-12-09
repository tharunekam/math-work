# Nine-point nonrational cores with five or six distances

Let A be a finite subset of the real plane with at most nine distances. Suppose that nine of its points realize one of the rigid nonrational field records in the [published catalogue](https://github.com/alonamit1729/planar-distance-sets/tree/8c970143bd3ad3daa185e199a86cc5b365028025/seven-distances/fifteen).

* Every one of the 128 six-color field records forces |A|≤17. Their residue upper bounds are 10 for one record, 11 for eight records, 12 for eighteen, 13 for nineteen, 14 for ten, 15 for twenty-eight and 17 for forty-four.
* Among the five five-color records, patterns 0,49,143,286 give upper bounds 17,15,15,12 respectively. Pattern 219 gives a bound of 19. Every nineteen-site extension of it has at least eight rare lengths by the residue frequency table.

These bounds hold at all physical real embeddings of the specified records. The two moving patterns and the four-color cores are outside this statement.

The finite calculation and its injectivity proof use [the ten-point verifier](../../ten-core-nine/fields/README.md). Nine pins with six old colors have three old spokes unless three spokes agree. For five old colors the same count forces one old spoke unless there is a circumcenter. If just one is old, the eight others take at most four fresh values, and at least two pin spokes agree. The observer is on both a specified old circle, centered at O, and the perpendicular bisector of two pins P,Q. Let V=Q−P, S=⟨V,V⟩, Δ=det G and J=(−(GV)₂,(GV)₁). For the old squared length f, set h=S−2⟨O−P,V⟩. Such an observer has coordinates O+(hV+TJ)/(2S), where T²=(4Sf−h²)/Δ. Both roots are retained. The two-old-circle and circumcenter options are retained as well. The exact fiber proof tests the old squared radius and the perpendicular-bisector equality on each mixed generator, as well as checking tangencies and every possible coincidence with other generators and core sites. Exactly 92,986 generator incidences passed for the six-color records.

The subset traversal uses the complete joint palette including every pair of new sites. It prunes on exceeding nine colors and counts all frequencies at each tested cardinality. No order-nineteen survivors exist in the six-color calculations.

Run `node grade-fields.js SEVEN_DISTANCES_DIRECTORY 0 635 6` and `node grade-fields.js SEVEN_DISTANCES_DIRECTORY 0 635 5`, where the directory contains certificates/L9.json and fifteen/solutions9.json from the linked revision. Their outputs are six-color-results.json and five-color-results.json. These are exact mathematical certificates with external catalogue input; the full geometric transfer has not been formalized in Lean.
