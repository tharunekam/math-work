# All vertical six-chord components are excluded

Consider the five marked unit phases 1, u⁻¹, u, v/u, v, with exactly six internal distances, inside a proposed order-at-least-17 counterexample with at most eight distances. The four irreducible vertical norm components have first-trace polynomials T−1, T+3, T²−3 and T. The trace −3 is outside the unit circle. The other three give primitive phase orders 6, 12 and 4. None supports this counterexample, including simultaneously vanishing nonvertical norm components.

| First phase order | Signed second-phase root bindings | Inadmissible host | Interval exclusion | Exact number-field bindings |
| --- | ---: | ---: | ---: | ---: |
| 4 | 1,664 | 8 | 1,640 | 16 |
| 6 | 2,830 | 12 | 2,808 | 10 |
| 12 | 11,788 | 32 | 11,752 | 4 |

At each first trace h, its irreducible phase lift U is fixed. The nonvertical components are projected onto the second phase by taking resultants with U, with reciprocal real trace factors and both relative signs retained. The entire set of IDs contributed by the vertical component is included in each fiber. When the vertical component alone carries six required observers, the additional nine-distance equalities supply a finite second-trace list even when no other component vanishes. Coordinate poles, coincidences of old chords, and repeated pins are treated explicitly. The phase-power metadata identifies conjugates by the index of their real algebraic trace and the sign of the imaginary part, so equality of small phase characters is exact.

Every candidate observer outside the two weak bisectors is determined by its ordered three old spokes, or two old projection levels on an ordinary bisector. The first geometric pass uses 100-bit directed interval arithmetic for these coordinates, their distances to all five pins, and their mutual distances. Nine pairwise disjoint squared-distance intervals violate the eight-distance budget. A potential site with an unresolved interval denominator is counted at full weight in this bound.

For each remaining binding, write the two phases in a primitive-element number field. Retain every field component which could meet the isolating box of the signed pair. All Cramer coordinates and their conjugates, the distinct actual sites, and the available squared distances are computed there exactly. Thirty bindings require this calculation. Twenty-eight have fewer than six jointly compatible calibrated sites. Each of the remaining two has exactly one eligible six-site calibrated subset and already uses all eight distance values. For a fixed eight-value palette, trilateration against the first three pins gives a complete bank of candidate sites, including both weak bisectors. Enforce the mutual squared-distance requirements by exact clique enumeration. Both resulting banks admit at most fourteen sites including the five pins.

Inputs and outputs are bound by vertical-complete.json. The codes m1, m2 and m3 correspond to orders 6, 4 and 12. Run fixed-first-fibers.py on the first traces −1,1 and 0,1 and −3,0,1 in increasing coefficient order, then fixed-physical.js and exact-physical.py. The two nonvertical two-parameter families still require their other isolated phase pairs.
