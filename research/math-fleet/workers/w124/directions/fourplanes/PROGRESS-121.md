# Four external planes on 120 and 121 direction blocks

Both witnesses preserve nine complete order-13 block orbits carrying the 52 secants of two disjoint thirteen-direction projections. A tenth candidate orbit is compatible with the full nine orbits across distinct orbits, but some of its individual translates meet in two directions. The additive search in `orbits.cpp` penalizes such within-orbit duplicates less heavily in this last orbit than other conflicts. After fixing the nine complete orbits, `last_orbit.py` exhaustively tests subsets of the thirteen translate indices for pair compatibility and adds any further compatible residual block. The frozen base rows reproduce the published tables deterministically.

| Direction packing | Tenth-orbit translates retained (0-based) | Ambient triples | Covered ambient pairs | Uncovered ambient pairs | Closed planes | Noncollinear triangle hulls verified |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 120 | 0, 3, 8 | 2,466 | 7,398 | 1,380 | 120 rooted and 4 external | 32,240 |
| 121 | 0, 1, 2, 3 | 2,486 | 7,458 | 1,320 | 121 rooted and 4 external | 32,500 |

Every direction block meets each projection in zero, one or three directions. No direction block is a secant of both projections. The four external planes are the two opposite sign selections on each projection. The independent verifier reads the four materialized incidence tables, verifies every ambient pair multiplicity and every internal plane pair, computes every noncollinear three-point hull, and counts the three disjoint lines for each plane line and off-line point. Both ambient tables are partial. The source for the rooted template is recorded in `rooted-templates.json`.

```sh
for n in 120 121; do
  python3 -B last_orbit.py core$n-base.txt restored-$n.txt
  cmp restored-$n.txt model$n/directions.txt
  python3 -B build.py restored-$n.txt rooted-templates.json rebuilt-$n --materialized
  python3 -B verify.py rebuilt-$n > rebuilt-$n/receipt.json
  diff -r model$n rebuilt-$n
done
```

The 120 base witness was found by the weighted search with seed 317; the 121 witness used seed 621. Each snapshot was frozen when it was first verified. Later search states need not preserve the same within-orbit graph. The base witnesses and explicit tables are the reproducible inputs.
