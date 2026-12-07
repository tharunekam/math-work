# A restricted predecessor search for the twelve-point two-hole case

This reduction identifies a complete smaller predecessor layer for an E=126, H=2 twelve-point template. The new predecessor enumeration remains pending recovery of the native executor.

## Established low-order inputs

The ten-point ordinary caps at hole counts zero, one and two are 67, 69 and 70. The order-nine bound E − 2H ≤ 48 gives caps 48 at zero holes and 50 at one hole.

The ten-point caps are recorded at research/math-fleet/workers/w67/runs/w67-712-r47483022840/computations/signed-twelve/low-endpoints/E71.md in commit 4721137379bee4104e0dbc12f79b0d9bd7b6c443. The note has Git blob 087f19e4f2bec18f1e1c49067f4d9e7a358de90f. Its verifier is c9ffdbcbea9932df2f95ea8bd4ccb3794c562c53, its complete E71-H2 log is b1143f35ba83a2a492d709c1a4cc9a2a4a301663, and bounds.json is 6c85c93f8203df286e3919b1b08be59d83f429da.

The prior order-nine E − 2H ≤ 48 packet is Git tree 2809793befe430531ad4b72ccc1a539b9d069ba1. The order-ten E − 2H ≤ 67 packet is tree c66aba0418ede2c1f4ef6f4fb96fcf480fcab80d. That tree contains README blob 6c80f2b4ecf11ed05f422d075a135787a6a7414c, exact JavaScript blob 09317b20d80f4a605c74b1ae19145a025208984d, and counts blob c078660e16d031e410475ddb1617ee2d605797fd. They record the 57 E=48, H=0 parent types, their 110 orientations and the completed E=68 rejection.

The local fixed-deficit implementation is w67-dec6/reconcile/e126h2/clone_cases.py with deficits-0.json, deficits-1.json and deficits-2.json.

The eleven-point caps 92, 94 and 95 follow from the ten-point caps by deletion averaging. At zero holes, 8E ≤ 11·67. At one hole, 8E ≤ 3·67 + 8·69. At two holes, if t vertices lie in both holes, the sum of the ten-point deletion caps is 11·70 − 6 − t ≤ 764.

## Degree and codegree constraints

Write p_v for ordinary degree, c_uv for ordinary codegree, h_v for hole degree and h_uv for the number of holes containing both endpoints.

At twelve points, the eleven-point caps imply p_v ≥ 31, 32 and 34 for h_v = 0, 1 and 2 respectively. Thus p_v − h_v ≥ 31, with strict inequality for h_v = 2. Since

    sum_v (p_v − h_v) = 3(126 − 2) = 12·31,

the two holes are disjoint. Their six vertices have degree 32, and the other six vertices have degree 31.

The ten-point caps imply c_uv ≤ 7 within a hole, c_uv ≤ 5 across the holes, and c_uv ≤ 6 whenever either endpoint avoids both holes. Let delta_uv be the applicable ceiling minus c_uv. These deficits are nonnegative integers.

A vertex on a hole has total codegree ceiling 2·7 + 3·5 + 6·6 = 65 and actual sum 2·32 = 64. Its deficit degree is one. A vertex outside both holes has deficit degree 11·6 − 2·31 = 4.

Delete all three vertices of one hole A. The remaining ordinary count is

    126 − 3·32 + 3·7 − delta(A) = 51 − delta(A).

The other hole remains, so the order-nine one-hole cap forces delta(A) ≥ 1. The deficit degree sum on A is three, hence delta(A) ≤ 1. Each hole therefore contains precisely one unit deficit edge.

## The zero-hole predecessor

Relabel the holes as 012 and 345 with delta_01 = delta_34 = 1. These two edges exhaust the deficit degrees of vertices 0, 1, 3 and 4. In particular delta_03 = 0, and delta_0k = delta_3k = 0 for each of the six vertices k outside both holes.

Delete vertices 0 and 3. The resulting ten-point restriction U has no holes and

    E(U) = 126 − 32 − 32 + c_03 = 67.

For each of the six hole-isolates k, its degree in U equals

    31 − c_0k − c_3k + 1_{03k ordinary} = 19 + 1_{03k ordinary}.

Since c_03 = 5, at least one of those six triples 03k is absent. Deleting the corresponding degree-19 vertex from U produces a nine-point E=48, H=0 restriction. The order-nine zero-hole cap makes this a maximum ordinary deletion.

Thus every twelve-point E=126, H=2 candidate has a ten-point E=67, H=0 predecessor with a maximum E=48, H=0 nine-point deletion. The complete retained E=48, H=0 roster has 57 isomorphism types.

## Exact restoration targets

Restoring vertex 0 to U produces the eleven-point E=94, H=1 restriction obtained by deleting vertex 3. Its only hole is 012. The three hole vertices have ordinary degree 27, vertex 4 has degree 26, and its other seven vertices have degree 25.

For each ten-point predecessor, choose the two old hole endpoints in 45 ways and the unique degree-26 vertex in eight ways. This attachment creates 17 forks and one hole. Restoring vertex 3 then creates 22 forks and one hole. Its link degrees at the old vertices are five on vertices 0, 1 and 2, six at vertex 4, seven at vertex 5, and six on the six remaining vertices.

The 57-parent E=67 extension census and both subsequent restoration stages remain pending. No exclusion of the E=126, H=2 endpoint has been credited from this reduction.
