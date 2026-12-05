# Six-point restrictions of H2

There are 908 ordered packet colorings on six points. Of these, 843 have no monochromatic true 5-set and 842 also have no monochromatic false 6-set. Among those 842, exactly ten contain joined chains of sizes (4, 4) or (5, 3). Each of these ten colorings corresponds to a different partition of the four interior vertices between the false and true chains with common endpoints. The other 832 colorings can occur locally in a hypothetical counterexample.

The enumeration starts with all 1,048,576 colorings. For each forbidden joined pattern, it tests all partial assignments with up to five signed triples against the 832 admissible colorings. The resulting minimal assignments have four signs each. They are exactly the ten actual consecutive-triple descriptions of those pairs of chains. The minimum cover contains ten templates and forty signed literals.

A separate check projects the sixteen deletion models onto all their six-point subsets, verifying 80,080 restrictions. The two full sharpness examples contain seven joined (5, 3) hexagons and thirty-one joined (4, 4) hexagons, respectively.

Run from this directory with Python 3 and CaDiCaL 2.1.2 to reproduce the table and compare the three explicit-outcome encodings.

```sh
python3 patterns.py allowed.txt >counts.json
python3 local_clauses.py local-clauses.json
python3 support_audit.py ../sharpness
python3 direct_cnf.py "$SOLVER" formulations.json
```

Using the ten translated templates produces 80,080 geometric clauses on the 16 points. The 560-variable formulation took 9,811 CaDiCaL conflicts at the default variable order, compared with 10,186 for the standard 1,040-variable encoding. The five-file submission continues to use the original checked geometry and its four positive LRAT certificates.
