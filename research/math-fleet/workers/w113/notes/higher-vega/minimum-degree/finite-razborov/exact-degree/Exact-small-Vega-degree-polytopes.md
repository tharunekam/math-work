# The physical minimum-degree polytopes at Vega indices two through seven

Use the original physical sites and deletion flags of `Regular-exact-every-index.md`. Matrix \(A\) is the original adjacency and \(w\) the integral regular vector with neighbor mass \(d\), total \(K=3d-1\). For normalized nonnegative capacities \(x\), the remaining constraints are precisely \(Ax\ge\mathbf1/3\). Put \(s=3Ax-\mathbf1\) and \(\lambda_j=w_js_j\). Then \(\lambda\ge0\), \(\sum\lambda=1\), and
\[
 x=\sum_j\lambda_j v_j,\qquad v_j={1\over3}\left({w\over d}+{A^{-1}e_j\over w_j}\right).
\]
The raw \(v_j\) may have negative coordinates, so the physical constraint \(x\ge0\) is imposed before checking any half. At most four rows need clipping in these 24 hosts. If an extreme point uses \(k\) positive raw coefficients, at least \(k-1\) independent active physical rows are necessary besides the normalization, since otherwise the support admits a nonzero feasible two-sided perturbation. Enumerate the support and these rows. The signed maximal minors determine its positive null vector up to scale. Reject zero or inconsistent signs, require every resulting physical capacity nonnegative, normalize to unit mass and deduplicate. Conversely every retained full-rank intersection is an actual vertex. The script rechecks all of the original neighbor inequalities and total mass in rational arithmetic.

|Index|Full host|Odd pole deleted|Ground site deleted|Both deleted|
|---:|---:|---:|---:|---:|
|2|27|17|17|11|
|3|30|20|20|14|
|4|33|23|23|17|
|5|36|26|26|20|
|6|39|29|29|23|
|7|42|32|32|26|

The compressed file contains all 612 exact extreme weights, the original matrices, the raw slack columns, and their active support data. Its decoded XZ SHA-256 is `925da391c693f37ed930810a1529f0d7c91304dc007f933738b891ee8f765be2`, and the 114,504 uncompressed JSON bytes have SHA-256 `dc4fbc9c5a9d41141c34cbbda22b096f4f310e5bbc730c00fd67854386bbb88a`. `literal-aggregate-extremes.json` contains the exact unsorted physical block sums \(A,B,C\), then the original six ring capacities and even/odd pole capacities, in that fixed order. The convex hull of the resulting columns is the exact projection. Zero deleted pole entries are retained. Run `python3 exact_vega_degree.py data 2 3 4 5 6 7` to regenerate each case from the adjacency rule alone.
