# Pair constraints for the residual five-hole profiles

Assume a thirteen-point template has F=E−H=161 and H=5. The two profiles in profiles.json have signed vertex degrees r_i=37+s_i, with s_0=s_1=1 and all other s_i zero. For a pair, write q_ij=c_ij−h_ij, where c_ij is ordinary codegree and h_ij is common-hole count.

## Low-order prerequisite

The ordinary eleven-point caps at hole counts zero through three are 92, 94, 95 and 96. Therefore F_11≤93 whenever H≤3.

The complete low-endpoint packet is tree e0f33a4faf2281b58c49aee56db58d2a71861c60, present at research/math-fleet/workers/w67/runs/w67-712-r47483022840/computations/signed-twelve/low-endpoints/ in commit 4721137379bee4104e0dbc12f79b0d9bd7b6c443. The bound table is blob 6c85c93f8203df286e3919b1b08be59d83f429da. README blob b50687677e9a49aabd4b3757a6d84ae33f867939 records the E97/H3 exclusion with 1,458 directions, and its independent receipt is e6da9508fbdbd730ee2d71a65934a4faf9e5621c. The E96/H2 averaging argument uses the ten-point caps in E71.md, blob 087f19e4f2bec18f1e1c49067f4d9e7a358de90f.

## Saturated signed codegrees

Let v have two incident holes and s_v=0. Deleting v and any i leaves at most three holes. Hence

    161 − (37+s_i) − 37 + q_iv ≤ 93,

so q_iv≤6+s_i. Summing over all twelve i gives an upper bound 74, equal to sum_i q_iv=2r_v. Every pair therefore attains equality,

    q_iv=6+s_i,
    c_iv=6+s_i+h_iv.

This applies to v=9 and v=12 in profile 7208 and to v=12 in profile 7210. The Boolean model enforces each ordinary codegree as an exact count of nonfork, nonhole triples.

## Additional structure in profile 7208

Vertices 9 and 12 have ordinary degrees 39 and codegree six. Deleting both gives E=94, H=1 on eleven vertices. Its only remaining hole is {4,5,6}.

The ten-point bound E−2H≤67 implies that the eleven-point E−2H degrees are one 26 and ten 25. For each remaining i, that degree equals

    25−s_i−h_i(U)+1_{i,9,12 ordinary}.

Thus triples {i,9,12} are ordinary for i=0,1,4,5,6. Exactly one of the six triples indexed by i=2,3,7,8,10,11 is ordinary. The resulting ordinary degree profile in U is 27 at its three hole vertices, 26 at one other vertex and 25 at the remaining seven vertices.

## Structure in profile 7210

Deleting vertex 12 gives E=127, H=3 on twelve vertices. Every signed degree becomes 31. The three remaining holes are disjoint, namely {0,1,3}, {4,5,6} and {7,8,9}. Their nine vertices have ordinary degree 32. The three hole-isolates {2,10,11} have ordinary degree 31.

## Computational status

The strengthened model retains the exact arc, fork, hole and tetrahedron constraints. These additional constraints use the stated low-order prerequisites. A returned SAT model is checked directly against every clause and against the original combinatorial definitions. Every completed UNSAT result requires subsequent certificate extraction and Lean registration.

The initial unconstrained 7208 run was interrupted by the execution-runtime replacement around 06:00 UTC on 7 December 2026. Its result is unknown. The new deadline adapter throws an explicit budget exception while preserving every completed numerical library operation. A budget stop is recorded with a null satisfiability value.
