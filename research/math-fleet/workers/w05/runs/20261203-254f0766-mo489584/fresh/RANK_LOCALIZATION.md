# Localization of neighboring equal-length sums in the gcd-one branch

Paper deductions, not a proof of the full root. They apply to the p=1 branch of BOUNDED_RANK.md. Put A_j={n≥0:f(n)≤j}. Thus A_0={0}. Write H for the eventual maximum rank. Each A_j for j<H has upper Banach density zero (finite initial exceptions do not matter).

## Localization near the previous layer

Fix 1≤q<H and d>0 with d,2d∈S. There is a finite R=R(q,d) such that

    x,x+d∈A_q  ⇒  dist(x,A_{q−1})≤R.

If not, take x with x,x+d in A_q at unbounded distances from A_{q−1}. The x tend to infinity since 0∈A_{q−1}. For any fixed L, take x at distance more than (L+3)d. In the relevant interval about x every point of A_q has length exactly q. At any such point y interior to the interval, R(y) contains neither d nor 2d: deleting that coin would give a point of A_{q−1} still in the interval. Given y and y+d in A_q, append 2d and d respectively to obtain representations of y+2d with q+1 terms. They differ, since the first contains a 2d and the second contains none. Uniqueness forces a representation with at most q terms. Induction constructs x,x+d,…,x+Ld entirely in A_q. As L is arbitrary, A_q would have upper Banach density at least 1/d, a contradiction.

A fixed difference |s−c| is localized as well when s∈S and c,2c∈S with s≠c. If the signed neighborhood is free of A_{q−1}, the two rank-q bases at difference |s−c| can be augmented with s and c in the opposite order to coincide in numeric sum. Their optima, free of either of these fixed coins sufficiently far inside the neighborhood, give distinct candidates; the common total is another member of A_q. It is a distance c from one of the original two low-rank points, contradicting the preceding paragraph on a sufficiently large neighborhood. The bound here can depend on s. One uniform version is that whenever y,y+s−c∈A_q and s≥c, either the appended candidates give the same multiset at y+s, or at least one candidate comes from rank below q, or both ranks are q and the sum lies in A_q, giving dist(y+s−c,A_{q−1})≤R(q,c). The last bound is independent of s.

## Counting the first translated two-sum collisions

Assume H≥3 and each positive difference of denominations has multiplicity ≤2. For fixed c with c,2c∈S, all but O_c(|S∩[1,X]|+1) unordered denomination pairs (a,b) with a+b≤X have {a,b,c} as their unique shortest multiset. Indeed all pairs whose sum is a denomination number O(|S∩[1,X]|): for each fixed a there are at most two pairs (b,a+b) of coins at difference a. For the other pairs a+b has shortest length two and uniquely determines {a,b}. If f(a+b+c)≤2, the preceding localization with q=2 gives dist(a+b,A_1)≤R(2,c). Only O_R(|S∩[1,X]|+1) possible totals up to X lie in these fixed-radius neighborhoods. All remaining pairs give f(a+b+c)=3, so {a,b,c} is the unique optimum.

Likewise the number of unordered-pair solutions a+b=n, u+v=n+c with n≤X is O_c(|S∩[1,X]|+1). Whenever both are two-sums, n,n+c∈A_2 and hence lie near A_1. Outside S the pair representations are unique. If either total is a coin, its pair representations, summed over all such totals, number O(|S∩[1,X+c]|); the other total has at most one pair representation unless it too is a coin. The case when both are coins has at most two possible n for fixed c, hence at most a fixed finite contribution independent of X. If X limits the individual summands instead of their totals, replace X by 2X in this statement.

## What the estimate does not supply

For an arbitrary s∈S, an H-term system can shorten a representation containing s without yielding a single-coin difference d,2d. The result above only handles a fixed c with its double, and the fixed-difference result for |s−c| does not say the same for s. In particular no bound for the total multiplicity of all H-term sums at lower-rank integers follows from this lemma.
