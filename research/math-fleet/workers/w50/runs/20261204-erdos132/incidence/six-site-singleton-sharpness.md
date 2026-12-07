# Six sites witness the sharp singleton threshold

Take the unit square A=(0,0), B=(1,0), C=(0,1), D=(1,1) and add the inward equilateral tips Y=(1/2,√3/2) on AB and Z=(√3/2,1/2) on AC. There are six distinct sites.

The four square sides and YA,YB,ZA,ZC have squared distance 1. AD and BC have squared distance 2. The five other pairs YC,YD,ZB,ZD,YZ all have squared distance d=2−√3. The frozen square field is Q and d is irrational. Replacing every occurrence of √3 in the coordinates by −√3 produces another labelled injective Euclidean placement with the same frozen lengths and the five marked squares equal to 2+√3. Thus the threshold seven in seven-site-essential-singleton.md is best possible for both the field-essential and the distinct-real-realization forms of the multiplicity bound.

The exact Euclidean metric source is incidence/SixSingletonSharp.lean, with the unordered pair enumeration in finite/SixSingletonRows.lean. checks/check_six_singleton_sharp.py reconstructs the 15 edge values over Z[√3] with coordinates doubled. The independently generated exact values appear in checks/six-singleton-sharp.json.
