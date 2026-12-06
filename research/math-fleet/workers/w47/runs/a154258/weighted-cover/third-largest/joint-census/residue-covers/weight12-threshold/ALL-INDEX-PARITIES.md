# Exact joint residue bounds across all four index-parity choices

Write the Fibonacci index pair as s=2i+e, t=2j+f, where e,f are fixed in {0,1}. On each of the four such choices take the four (s,t) modulo six pairs with both indices eligible, with Fibonacci shifts of parity opposite to the requested input, and with at least one of the two Fibonacci numbers odd. The complete four-sheet grid has 16M² index pairs modulo 6M for each parity. All prime residue assignments are shared between the four sheets.

For p>5 the Binet calculation in weight12-ternary-four/THEOREM.md applies unchanged to x=α^(2i) and y=α^(4j). The equation still has the form Ax+B/x+Cy+D/y=E. Now AB=−(−1)^e/5 and CD=1/25. The two products are unequal for every characteristic under consideration: 5·(−1)^(e+1)=1 would imply that p divides six or four. The smooth-boundary and quadratic-discriminant arguments, the Corvaja–Zannier characteristic and subgroup terms, and the elementary degree-two bound apply to each sheet. The shift by (e,f) translates torus constants and does not change their orders. Characteristics 3 and 5 are directly enumerated. For the remaining groups the four individual upper bounds can be summed. For every recognized period d≤360, the replay instead counts one residue simultaneously on all four sheets, giving the exact maximal load.

For every listed core subperiod K the search enumerates choices for the low primes by integer frequency tables on 16K² positions. At each node a lower bound on surviving positions is the remaining size minus the sum of the individual largest classes. Once that bound exceeds the threshold no descendant can cover its complement. Any residue whose own class is too small to reach the threshold is checked by this same inequality. A subperiod witness lifts to precisely (M/K)² positions before higher primes are subtracted.

| Normalized M | Input parity | Core K | Search nodes | Guaranteed surviving positions | Compatible positions |
|---:|---|---:|---:|---:|---:|
| 196830 | even | 90 | 12 | 1607672 | 619872782400 |
| 196830 | odd | 90 | 6 | 3653003 | 619872782400 |
| 157464 | odd | 72 | 12 | 2593512 | 396718580736 |

Run `node verify-weight12-multisheet.mjs weight12-threshold/all-index-parities.json` from the residue-covers directory. The code checks the signed direction of every comparison and rebuilds the full joint frequency table. These sector bounds exclude any full congruence cover with the corresponding joint normalized conductor. They do not claim that the original unrestricted number theory problem is solved.
