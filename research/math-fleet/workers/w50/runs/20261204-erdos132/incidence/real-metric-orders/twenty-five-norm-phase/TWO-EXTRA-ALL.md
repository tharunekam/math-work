# Two rare distances whenever the F25 top chart loses at most two sites

Let S be any Euclidean configuration of at least five points with a conjugation-stable place over five, residue F25 and Frobenius residue conjugation. Normalize the top difference grade into the integral chart. If choosing one site per occupied residue digit discards at most two sites, then S has at least two positive distances each used by at most |S| unordered pairs. This allows equilateral triangles, arbitrary ramification and any arrangement of the deeper pairs.

TWO-EXTRA-SITES.md covers five through twenty-five physical sites. ONE-EXTRA-ALL.md covers the 26-site case with one extra, so only (s,t)=(24,2),(25,2) remain, where s counts distinct digits and t counts additional sites. These cases have n=26 and 27 respectively. More sites cannot satisfy t<=2 in a 25-digit chart.

There are at most three internal pairs. Under a one-rare hypothesis all their true lengths equal the diameter, and all cross lengths are abundant, with at least n+1 witnesses each. Each bank has at least two cross lengths by the twenty-digit unit-norm obstruction. On s=24 and 25 distinct digits take one representative of every digit. A bank gains at most 6t+t(t−1)/2=13 edges from the extras. Its total weighted size is at most 82 and 88, respectively (see no-eight-hue-mate.json), so no bank can have four abundant lengths. At least one bank must have three by REPEATED-DIGIT-NINTH.md. Since n+1>13, every abundant true length is already seen among the representatives.

Pad each bank to three observable slots and normalize an arbitrary representative edge to 0,1. A particular observed slot j contains f_j representative edges. If g_j≥1 abundant true hues share that slot, it must receive at least max(0,(n+1)g_j−f_j) extra edges. For each possible total bank count m=2 or 3 partition m as the sum of the g_j over observed slots. Minimize the sum of the required extras over all such assignments. The coarse necessary test uses a budget of 13 in each bank, with m=3 required somewhere. For its surviving charts, enumerate both extra residue digits with repetition, allowing a triple in a single digit. For each actual choice count its added edges in all four norms, including the extra-extra pair exactly when the extra digits are different. The bank requirements must hold simultaneously in those actual capacities.

The affine tangent alternative is excluded on all supports of at least 23 sites by the argument in ONE-EXTRA-ALL.md. Enumerate the ring and remaining nonaffine tangent charts. Visits below include a clique once per feasible padded portfolio in which it occurs; uniqueness of that count is not used for exclusion.

| Distinct digits | Local chart | Feasible padded portfolios | Clique visits | Pass coarse capacity | Pass actual placements |
|---:|---|---:|---:|---:|---:|
|24|ring|94|1,632,816|0|0|
|24|nonaffine tangent|616|50,968|0|0|
|25|ring|94|79,500|0|0|
|25|nonaffine tangent|616|2,360|200|0|

Run `node full-plane-two-mates.mjs 24` and `node full-plane-two-mates.mjs 25`. Together with the earlier finite proofs this supplies an ordinary, computationally checked theorem for the entire stated class. The combined Lean theorem remains to be checked.
