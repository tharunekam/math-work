# A finite start for the consecutive unit-cubic obstructions

Let the ranks of a strictly increasing positive-indexed sequence of nonnegative integers be (a(1),a(2),…). Assume that each three-term sum determines its multiset of summands, including repetitions. Every prefix of length at least **2,254,145,438,491,136** contains **at least floor(N/1000)+1 consecutive ranks** where (a(j)>j³). A smaller 121-bin certificate proves the same assertion with denominator 2048 beginning at **2,252,937,086,318,400**.

Both certificates use B=2^45. For the first put s=floor(B/960); the second uses s=floor(B/1980). In each case the charged pair inequality excludes all rank-by-rank caps (a(i)≤(i+t s)³) simultaneously through rank tB at every positive integral dilation t. It suffices to apply the rank-bin obstruction once on the undilated grid. On replacing the rank by t times its original value and the physical coordinate by t³ times its original value, squared signal and primitive test cost grow as t^10; the shared-row contribution grows as t^9. The exact finite tests and endpoints are as follows.

| denominator D | nonempty rank bins | ordered bin pairs | floor(10^9·squared signal/test cost) | B | s |
|---|---:|---:|---:|---:|---:|
| 1000 | 694 | 481636 | 1000288561 | 35184372088832 | 36650387592 |
| 2048 | 121 | 14641 | 1000991148 | 35184372088832 | 17769884893 |

For (N≥64(B+s)) take t=floor(N/(B+s)). Since (64(t+1)≤65t) and (65(B+s)≤64Ds), we have (N/D≤ts). For the rank with (a(i)>(i+ts)³), each of the ranks (i≤j≤i+ts) satisfies (a(j)≥a(i)>j³), and its right endpoint is at most (t(B+s)≤N). The stated number of consecutive ranks follows.

The integer data and complete independent checker are `additive-run-small-1000.json`, `additive-run-small-2048.json`, and `additive_run_small_check.mjs`. Run `node additive_run_small_check.mjs additive-run-small-1000.json` and then repeat for the denominator-2048 file. It reconstructs every rank and physical boundary and all ordered bin contributions from the integer input. It checks every square-root admissibility bound, the strict separating product and the dilation endpoint inequality. Both statements here are finite integer calculations with a mathematical deduction. The larger global conjecture remains open.
