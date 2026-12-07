# Stronger sparse-half bounds at Vega index three

For the four Vega hosts of index three with all neighborhood masses at least 1/3, the common unordered upper bound is **25061/1260000**, less than 199/10000. For a fixed weighting express the capacities as a convex combination of the known degree-polytope vertices. Each listed priority order gives a physical greedy half at each vertex. Interpolate quantities of the same priority with those convex coefficients. Every coordinate is feasible and total mass is 1/2. Exact upper bounds on the unordered polarizations at every pair of vertices imply the same upper bound on the mean cost throughout the polytope. Some interpolated half attains at most its mean.

| Deleted original vertices | Corners | Priorities | Largest mixed bound |
|---|---:|---:|---:|
| None | 30 | 15 | 16657/840000 |
| Core 5 | 20 | 23 | 25061/1260000 |
| Apex 15 | 20 | 15 | 2139739/108000000 |
| Core 5 and apex 15 | 14 | 21 | 3217037/162000000 |

Two exact enumerations agree on all four bounds and 990 vertex pairs. One forms every corner from the signed inverse and checks integer box-constrained halves. The other reconstructs the boundary vertices directly from the original degree inequalities. From the parent minimum-degree directory run `python verify_degree_threshold.py strengthened-degree/improved-index-three.json` using the original verifier and `vega_degree_vertices.py` at 20ef17edf0ba777540de66e6d88a52519a72df53. Its raw result is original-i3-replay.json. The signed-inverse result is improved-index-three-replay.json.
