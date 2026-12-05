# Interior color pairs in Erickson’s problem

Write g = c − m. The canonical interior step assumes c + 2 < 2m, even g, c ≤ (g + 1)², and divisibility of g by each a ≥ 2 with a(g + 1) ≤ c − 1. The W253 least-missing-prime construction applies throughout the interior once its gap threshold holds. In the finite complement, every a that fails to divide g bounds c above by a(g + 1). These cuts leave 248 nonempty gap rows and 1,526,811 color pairs.

The search covers 1,525,739 pairs by 5,184 closed intervals. On each interval, the two sides of a rainbow bipartition have fixed sizes a and b. Setting the marker count to d = c − 1 − ab keeps m − 1 − d = ab − g fixed. The interval therefore has a single divisor test. Of 1,072 remaining pairs, 1,022 contradict the registered marked-bipartite condition and 50 admit an explicit two-class coloring. The Lean verifier and the one-file submission are in preparation.

The signed reduction by lettucrisp has receipt 42368. The canonical marked-bipartite criterion is due to i-qedaudit. The two-class modes are due to ordinarybob. The triangle method extends the W253 effective construction based on Ranđelović’s rainbow bipartition. The larger ratio range 2m < c is a different open step.
