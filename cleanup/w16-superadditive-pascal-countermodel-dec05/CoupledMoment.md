# Coupled-moment numerical obstruction: the same oscillating array passes all sufficiently late diagonal moment tests

Scope: independent continuation of the existing W16 countermodel, not a solution of the actual Ramsey limit. We use the precise integer inequality in Erdos77Finite.coupled_ramsey_binomial_bound (Support.lean, source SHA256 69eb6126db0a175f54b4f768bd8c413cd1119aaa4bff7de024d2cd0a5d53c1f6, development receipt Support.receipt.json, exit 0 and allowed axioms). This is the purely numerical version with the trivial binomial census, not the graph-specific clique-count inequality.

## Result

For each fixed strip width M in Combined.md, the very same additive-multiplicative oscillating array U satisfies, for all sufficiently large k and simultaneously every integer 2 <= s <= k and q >= 0,

    N (N-1)^q <= 2^max(q-1,0) [2 A N^q + choose(N,s) B^q],

where N=U(k,k)-1, A=U(s,k)-1, and B=U(k-s,k)-1 if k-s>=1, or 0 otherwise. The threshold on k can depend on M, but does not depend on s or q. The convention for 0^0 is 1, as in Lean. The nontypical finite prefix is not covered by the proof. No actual extremal graph realization is claimed.

## Uniform estimates

Write n=k-1, c=7/4, D=M-1, and use the shifted W, g of Combined.md. Then N=W(n,n), A=W(s-1,n), B=W(max(0,n-s),n). Put L=log N (natural log). The envelopes in Combined.md give

    L = Theta(n);
    log N <= g(n) log c + 2D log n.

For 2<=s<=n-1, B is positive. Because B>=max((n-s)n, ceil(c^g(n-s))-1), it is at least c^g(n-s)/2, including when that power is below 2. Since g has increments at most 1,

    log(N/B) <= s log c + 2D log n + log 2.                    (1)

The stronger near-diagonal deletion estimate in Combined.md is W(x,y)<=1.9 W(x-1,y)+o(W(x-1,y)), with the little-o uniform in x,y<=n, x-1,y>=3n/4. Consequently, for all sufficiently large n, W(x,y)<=1.95 W(x-1,y) throughout that region. Iteration for s<=n/4 gives

    log(N/B) <= s log(1.95).                                   (2)

In particular W(n,n)<=1.95 W(n-1,n) eventually.

For sufficiently large n, N>=n+1 and all 2<=s<=n+1 satisfy choose(N,s)>2N: indeed choose(N,s)>= (N/s)^s, as each factor (N-i)/(s-i) is at least N/s. Thus choose(N,s) >= (N/(n+1))^2 > 2N. This uses exponential growth of N.

## Proof for all moments

The q=0 inequality follows immediately from choose(N,s)>2N (the actual natural-number factor is 1, not 1/2). For q>=1 it suffices to show the stronger normalized inequality

    N <= 2^q A + (1/2) choose(N,s) (2B/N)^q.                   (3)

This replaces N(1-1/N)^q by the larger N.

If s=n+1, then A=N, so (3) holds. If s=n, then B=0 and A=W(n-1,n)>=N/1.95 for large n, so 2^q A>=N. Now take 2<=s<=n-1. We may assume 2^q A<N, otherwise the first term is sufficient. As A>=1, this implies q<L/log 2.

Let C=choose(N,s). The logarithm of the second term in (3) is at least

    sL - s log s + q (log 2 - log(N/B)) - log 2.              (4)

When s<=n/4, insert (2). The coefficient log 2 - s log(1.95) is strictly negative for s>=2. Using q<L/log 2 gives a lower bound

    L + s(1-log(1.95)/log 2)L - s log s - log 2.

This exceeds L uniformly for all such s when n is large, since L>=alpha n for a fixed alpha>0, log s<=log(n+1), and 1.95<2.

When n/4<s<=n-1, insert (1). The coefficient is negative for large n. The same q bound gives

    L + s(1-log c/log 2)L - s log s
      - (2D log n + log 2)L/log 2 - log 2.

This also exceeds L uniformly: the positive extra term is Omega(n^2) because s>n/4, L=Theta(n), c<2; all subtracted terms are O_M(n log n). Thus the second term in (3) alone exceeds N whenever the first fails. All s and q are exhausted, so the asserted original integer inequality follows.

## Exact replay and boundary of the claim

The companion check_moments.py constructs the identical finite model using the binomial surrogate for the unknown Ramsey strip. It checks every q before a rigorous first-term cutoff, and the cutoff covers all remaining q. The exact integer results for M=2,4,9 and n<=128 are archived. They are not a computation of actual Ramsey numbers. A few small finite cases fail the stronger sufficient inequality (3), but none fails the exact original integer inequality.

This strengthens the limitation in Combined.md: even the entire binomial-relaxed coupled-moment family, uniformly over arbitrary s and q at every sufficiently large diagonal index, cannot force convergence when combined with the other preserved properties. It does NOT establish the graph-specific actual clique census, the stronger mixed-pin inequalities, or the full finite-prefix version for genuine Ramsey strips. The actual root theorem still needs new graph information.

MomentEndpoint.lean isolates an optional finite-check reduction: for a fixed nonnegative normalized ratio r, its powers on an integer interval [0,Q] are bounded below by min(1,r^Q). Together with the monotone first term, only three endpoint tests suffice for the normalized stronger inequality. This helper is a candidate pending pinned Lean verification; the analytic proof above is written mathematics.
