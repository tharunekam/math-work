# Explicit graph changes in the bounded-cycle certificate

The earlier paired verifier reconstructs each graph from a shared base mask and the colexicographic rank of its changed positions. The rank saves space, but it scans 6,395,791 potential positions across the complete certificate. The new encoding writes one byte for each changed position. All 210 possible edge bits fit in a byte. Reading the 291,082 actual changes now takes one recursive step per changed position.

The new source reader preserves each original row's variable header, basis mask, excluded neighbors and residual witness bits. It checks the changed-position list against the original graph edge archive, then reverses the encoding and recovers the entire previous Lean source file byte-for-byte. This verification passed individually at every distance from two through nine. The largest isolated numerical module is 498,501 bytes.

The graph kernel constructs the symmetric adjacency matrix directly from the triangular mask. It shares that matrix between ordered neighbor lists and the exact path searches. The bounded coordinate table used by subgraph witnesses is represented by 210 ten-bit fields. Its original mathematical theorem still checks every possible coordinate in Lean.

The first native run regenerates all inputs for distances nine, eight, and seven, which have 251, 653, and 1,425 rows respectively. Each target retains its exact graph statement and its own command and axiom audit. The latest timing for the earlier bit-search-only distance-nine replay was 134.687 seconds, compared with approximately 114.9 seconds for the original paired representation on another Windows runner. The new version needs its own measurement.
