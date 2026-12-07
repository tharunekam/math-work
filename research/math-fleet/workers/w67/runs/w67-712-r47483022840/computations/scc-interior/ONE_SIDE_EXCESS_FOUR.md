# One-sided excess forces opposite mass above four

For the normalized coefficient-eight block inequality, every support-minimal stationary counterexample whose strictly positive excess lies entirely in part \(B\) has
\[
A>4 .
\]
There is no constraint on the full containing-part mass \(B\), the number of vertices, or the number of excessive vertices. In particular the part containing all excess would need at least five strictly active vertices to dominate the opposite mass. For any support with at most four strictly active vertices per part, strict excess is therefore present in both parts.

As in ONE_SIDE_SMALL_PART_FOUR.md, a missing path with endpoints in \(B\) has completion mass at most \(A-1+r_s\), where \(s\) is its source. For a missing path \(s\to b\to t\) with endpoints in \(A\), every possible fourth vertex is an **outneighbour of \(t\)**. All excess lies in \(B\), so \(U_t\le1\) for every \(t\in A\), including residual-wall vertices. Hence such a path has completion mass at most one for every containing-part mass \(B\).

Sum these two capacities over the two path types. Nonnegative residuals allow the second type's source charge to be bounded by the full weighted missing marginal. With the notation of INCOMING_PATH_MOMENT.md this gives
\[
8Q\le m_{AAB}+(A-1)m_{ABB}+6Z_AZ_B-3C .
\]
This is the precise incoming upper bound used in the scalar proof of ONE_SIDE_SMALL_PART_FOUR.md. No other step of that proof uses \(B\le2\). The result follows from its negative residual \(-761171/24521400\). If all excess lies in \(A\), interchange the two parts.

The attached integer diagnostic chooses missing path covers in small bipartite orientations. It verifies both incidence capacities for every chosen face, including examples with \(B>2t\) at integer threshold \(t\). The existing analytic proof and the Lean endpoint source require no changes. Run `node verify_one_side_hybrid_capacity.mjs`. This statement concerns the stationary square-cover block problem.
