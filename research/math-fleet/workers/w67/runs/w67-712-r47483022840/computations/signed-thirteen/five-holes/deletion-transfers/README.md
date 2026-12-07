# Hereditary transfer of the actual five-hole incidence records

The input is the exact survivors array from h5-linear-certificates.json in the signed-thirteen five-hole incidence archive at blob 8f37e4a9532b8bc2cd653ab3201916a5ae980511. The archive is pinned in tree 9ff33a950e4f509c614b17b0f764dd7582d942bd. Its gzip CRC32 is 12bfa31f and the inflated tar has 757,760 bytes.

## Indices and marks

The index is the zero-based line number in h5-types.txt. A line contains special_count followed by thirteen five-bit signatures. To reconstruct hole h, put vertex v in that hole exactly when bit h of signatures[v] is one. The vertex positions are zero-based. Every hole has exactly three vertices and all five are distinct.

All 48 records have special_count equal to two. Vertices 0 and 1 have signed degree 38, and vertices 2 through 12 have signed degree 37. The exceptional vertices remain marked even if their signatures coincide with regular vertices. The verifier cross-checks all 48 zero-based indices against the complete archived type roster.

The arrays in intervals-92.json are the exact final signed pair-codegree intervals from h5-generic-six.out. Their 78 coordinates are in lexicographic order i<j. The independent ordinary-codegree propagator in the incidence packet reproduced these bounds.

## Three independent deletion tests

Deleting a regular vertex d leaves signed score 161−37=124. If exactly two holes remain, the twelve-point restriction has E126/H2 and is excluded by tree 417a14677e779c1d62deef60b2b6079b085060dd.

If three disjoint holes remain and every pair q_kd is fixed at r_k−31, the twelve-point restriction has E127/H3 and all signed degrees equal 31. Its exclusion uses the normalized degree-histogram reduction and the complete four histogram cases. The finite A case is tree 8fd30331475e04581d5f2429a62c64357c9763ee. The C case is tree e6a1f01fb280a17890b58131e166024c71c7ecf6. The B and D cases use their separate exact arithmetic arguments. This transfer remains conditional on that complete E127 combination.

Deleting regular vertices i,j with fixed q_ij=6 leaves signed score 161−37−37+6=93. If exactly one hole remains, the restriction has E94/H1. For a surviving hole vertex k, its ordinary degree is
r_k−q_ki−q_kj+w_kij+1,
where the signed triple value w_kij is at most one. The verifier uses the lower bounds on q_ki,q_kj to bound this degree by 27.

In every E94/H1 eleven-point system, deleting a hole vertex leaves at most 67 ordinary triples on ten points, while deleting an outside vertex leaves at most 69. Thus the three hole vertices have degree at least 27 and the eight outside vertices have degree at least 25. The degree sum is 282, one above the sum of those minima. If all three hole vertices have degree at most 27, the profile is exactly three hole degrees 27, one outside degree 26 and seven outside degrees 25. That marked profile is excluded by tree c71b9646725a0eababbb25d69137448851e84244.

For instance, canonical index 4130 has signatures [1,1,2,2,2,4,4,5,8,8,16,16,24] and holes {0,1,7}, {2,3,4}, {5,6,7}, {8,9,12}, {10,11,12}. Removing 7 and 12 leaves the sole hole {2,3,4}. Their pair codegree is exactly 6, and all three surviving hole degrees are at most 27. This proves the marked E94 exclusion for index 4130.

The result records all passing deletion choices. Its cases can overlap the prior double-pair cuts. A missing transfer means only that none of the three tests applied. Run node verify-transfers.js to regenerate the report from the two unpacked JSON files.
