# Fixed lists in Paley witness powers

For the five-point core, take the nine priced outsiders. Nine of the ten actual witness rows contain exactly two priced outsiders, and the remaining row contains exactly one. At length s, write V for the full set of 9^s priced words and B_I for each of the 10^s products of old witness rows restricted to V. For every positive integer t,
    
    sum_I |B_I|^t = (9*2^t+1)^s.

For a fixed list size K choose a real target base r satisfying

    r^K * (9*2^(K+1)+1) < 9^(K+1).

Independently retain each element of V with probability p=(r/9)^s. Delete one point from each initially retained (K+1)-subset lying in some B_I, counting repeated subsets at most once or overcounting them by I. The expected number remaining is at least

    r^s - (1/(K+1)!) * (r^(K+1)*(9*2^(K+1)+1)/9^(K+1))^s.

This is r^s(1-o(1)). The largest code with list size K therefore has liminf root at least

    (9^(K+1)/(9*2^(K+1)+1))^(1/K).

For K=12 and r=106/25, cross multiplication gives exactly

    25^12 * 9^13 - 106^12 * (9*2^13+1) = 3149776092290802933130335881 > 0.

Also (106/25-2)^2=3136/625 > 5. Thus the fixed-list size 12 construction has lower rate at least 106/25, strictly exceeding the fixed-list size one rate 2+sqrt(5). The one-letter model and all witness rows are identical.

For a list budget K(s) tending to infinity, use monotonicity in K to take any constant cap K in the lower bound, then let K increase. The above bases tend to 9/2. If in addition K(s)^(1/s) tends to one, the fractional cover 2^s |S| ≤ 9^s K(s) gives the matching upper limit. This includes arbitrarily slowly divergent budgets, extending the earlier linear-list calculation.

These are first-moment arguments for the fixed Paley witness model. Present verification consists of exact rational arithmetic and a finite row census; full kernel verification of the variable-list argument is pending. No assertion about the unrestricted diagonal Ramsey limit follows from it.
