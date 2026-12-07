# Conditional translated-plane equalities for ten values of the first signed pencil

These are necessary restrictions on the rooted 2,187-point specimen 323. The first twelve possible signed values on direction 41 contained two contradictions, at 103 and 147. The other ten values produced the plane identifications below. None of the ten has been ruled out by this step.

Fix one of the ten signed values and close all previously known positive memberships under the signed lines. Two translated planes with four common points must coincide. For three common points, a disagreement between their computed signed sum and an already prescribed pair direction also proves that they coincide. Equating the planes equates their incidence at every ambient point, including previously undecided exterior memberships. Once a plane contains distinct points x and y and excludes z, the signed total x+y+z is forbidden on each of the three pair directions. All sums and shifts here are in the seven-dimensional ternary vector space.

| Signed value | Additional plane equations | Independent new incidence identifications |
|---:|---:|---:|
| 104 | 28 | 33469 |
| 115 | 39 | 45338 |
| 123 | 38 | 45563 |
| 124 | 41 | 46734 |
| 126 | 30 | 36196 |
| 142 | 30 | 30474 |
| 144 | 23 | 27298 |
| 145 | 34 | 37454 |
| 153 | 23 | 27238 |
| 154 | 18 | 22387 |

The independent Python checker validated 694,306 preliminary signed line identifications and the complete 304 plane equations. They contributed 352,151 further incidence identifications without forcing any additional positive point or an immediate contradiction. In the case with signed value 104 the 28 equations forced 1,940 new exterior memberships. Projecting those exterior memberships removed 190 previously viable long signed families, with three signed entries per family. Three other raw exclusions were incompatible with the original or assumed signed directions already. In the case with signed value 115 the 39 equations forced 6,261 new exterior memberships, eliminating 721 previously viable long families and one short direction. The compact ten-witness dataset furnishes one independently verified new exterior membership in each case, requiring twelve physical line identifications in total.

Each row in `translated-plane-equations.json` has the form `[left,right,shift,count,...shared]`. The left plane equals the right plane translated by the recorded shift. The shared labels are in left-plane coordinates. `receipt.json` pins the original marker, the entire class and incidence arrays, the preliminary signed forests, and the checks for the ten rooted branches. The masks are conditional on the represented value of direction 41.

The source `project-glued-planes.cpp` discovers the equations and writes the signed masks. It reads `native-initial.txt`, `physical-6118.bin`, `export.groups`, `forbidden.raw`, and the case-specific `trace-T.bin` and `points-T.bin` from the signed pencil's verified conditional-forest replay. Compile it with `c++ -std=c++17 -O2 project-glued-planes.cpp -o project-glued-planes` and run from that data directory with the ten values as arguments. Run `python3 verify-glued-planes.py WORK complete 104 115 123 124 126 142 144 145 153 154` to replay the physical lines and translated planes. Run `python3 audit-plane-delta.py WORK 104 115` to independently rebuild the two reported full signed differences. The latter uses original exterior and membership classes, enumerates every newly transferred exclusion, and looks for any preceding signed obstruction over all physical positive pairs. The raw difference excludes earlier signed consequences, and the viable family counts also exclude orbits incompatible with the original and assumed directions.
