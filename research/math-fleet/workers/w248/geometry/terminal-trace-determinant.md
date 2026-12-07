# Determinant reconstruction from the two sparse trace marginals

This refinement supplements the direct arithmetic bounds in sparse-terminal-trace.md. It uses exactly the same input tables: M(t,c) and P(t,y), with t=tr g and y=tr(gS)=b−c. All calculations are over the original coefficient ring ℤ/n.

For a trace t, take one occupied lower-left residue c and one occupied rotation-trace residue y. Then b=c+y, d=t−a and the determinant condition is

    a(t−a)=1+c(c+y).

Enumerating the roots a gives every admissible matrix with this pair of projected labels. The method involves no division, primality assumption, or lifting ambiguity. At an odd level one may equivalently use the trace-circle equation (2a−t)²+(2c+y)²=t²+y²−4.

Every original sphere is invariant under inversion and D-conjugation. Away from ±⟨T⟩ the distance is also invariant under central negation, since both signs require at least one rotation and switching that rotation changes the sign at equal length. An entire orbit under these symmetries must therefore be selected or absent. Remove orbits extending outside the candidate support. Give each remaining orbit a Boolean variable. For each of the two prescribed frequencies, its equation counts every orbit with its exact multiplicity in that fiber.

The deterministic rule fixes an orbit to zero if its fiber contribution exceeds the remaining requirement, and to one if removing it would leave less capacity than required. Repeat to stability. The marked neighbors of forced-in points outside the surviving possible set are certified exterior vertices. In the six listed exceptional profiles a finite branching computation enumerates every remaining binary solution, verifies its two exact frequency vectors independently, and calculates its full bilateral exterior. Taking the smallest over all solutions gives a certificate for the original final sphere without supplying it to the solver.

## Original and independent replays

Some 123 of the 187 archived odd terminal sets and 109 of the 176 independently generated consecutive sets are completely reconstructed by forced orbit states alone. The bound from these states, the direct sparse inequality, and enumeration of the six residual cases together certify a bilateral exterior at least twice the terminal population on **all 363 levels**. Of these, 142 archived and 166 independent levels certify at least three times the mass.

| n | Terminal size | Compatible symmetric sets in exact search | Smallest exterior | Largest exterior |
|---:|---:|---:|---:|---:|
| 39 | 80 | 1,536 | 206 | 414 |
| 47 | 14 | 2 | 32 | 60 |
| 51 | 16 | 12 | 52 | 80 |
| 865 | 34 | 48 | 106 | 154 |
| 1051 | 22 | 2 | 64 | 72 |
| 1107 | 14 | 16 | 32 | 72 |

Thus the unrefined sparse estimates 40 at 1051 and 20 at 1107 become 64 and 32, respectively. At the three heavier independent levels the projected tables force the unique terminal support, and hence its exact bilateral exterior: 152 for 44 points at 1115, 260 for 76 at 1135, and 308 for 86 at 1151. These are exterior sizes, which may be smaller than the full penultimate sphere.

The standalone check `python verify-terminal-trace-determinant.py` reads the original files, verifies all exterior comparisons and all six complete candidate searches, and compares with terminal-trace-determinant-results.json.
