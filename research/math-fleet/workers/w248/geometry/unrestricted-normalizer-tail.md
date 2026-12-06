# Upper-tail estimate retaining all four translations

Fix an original signed rank r≥3 at level n>2. Use B for the complete normalizer of {T,T⁻¹}, b_j for its rank-j count, and the representative distance profiles f_a(k) from 2e9c9d705456db89a93f4777e41d04768b69253e. Let U be all elements outside B at distance at least r. Use all four left and right T,T⁻¹ moves on every sheet, and include U itself; write N for the resulting closed neighborhood. Its part outside U consists of |N|−|U| distinct preceding points outside B, since translations preserve c and, when c=0, preserve a,d as well.

Form E from the matrices ±Sg(a,k) and ±g(a,k)S at every representative having f_a(k)=r. Each is at r−1. Its intersection with B is empty. The following exact arithmetic lower bound then works without choosing a side or estimating overlap:

    g_(r−1) ≥ |N|−|U|+b_(r−1)+|E∖N|.

A cheaper scalar bound only needs the counts of exposed translation indices and a few entries on the actual rank r. An exposed index satisfies f_a(k)=r and f_a(k±1)≤r. Let v be the number of exposed indices, and q the number of exposed indices with k=0. There are 4v−2q distinct corresponding mixed points. For each actual non-B rank-r matrix [[a,b],[c,d]] with c²=±1, count one contact if a=±c and one if d=±c. Call their total J. Then

    g_(r−1) ≥ |N|−|U|+b_(r−1)+max(0,4v−2q−J).

For a left-rotated mixed point, a right translation arriving there would have to come from the same first column and an index k or k±1. Exposure rules this out for U because the corresponding mixed distances there are at most r−1. Arrival by a left translation requires a parent with a=±c; since c is a unit and n>2, at most one of its two left moves can give a=0. The parent necessarily has distance exactly r by the word-metric step. Interchanging left and right gives the bottom-right contact test for a right-rotated mixed point. Counting the two possible contacts separately when the same parent satisfies both covers all remaining overlaps. This proves the inequality for the original group without an asymptotic estimate.

Applying both formulas independently to all 980 last-five-rank instances at 3≤n≤199 yields 955 actual adjacent certificates. The exact and the scalar versions certify the same 955 cases. The exact lower improves 878 of the 980 previous one-sided protected-sheet bounds, and all previous certificates remain valid. At n=29, r=D−4 the bound improves from 3834 to 3874 against a required 3818. Arbitrary middle-rank lower growth for the nonnormalizing upper tails remains open. Reproduce the byte-exact table with `node verify-unrestricted-normalizer-last-five.mjs`.
