# A uniform spacing bound for Singer and Bose difference sets

Let G be the largest clockwise spacing between successive marks. For every cyclic perfect difference set of order r≥2, and every cyclic Bose relative difference set of order q≥3, the largest spacing satisfies

    10,000 kG > 15,001 M,

where k is the number of marks and M the cyclic group order. The bound holds for every such set and hence for each translation and unit dilation. Cutting out the G−1 empty sites gives k integer Sidon marks in at most M−⌊15001 M/(10000 k)⌋ sites. In particular the result applies at every prime-power order in the indicated ranges. The Bose lower cutoff is sharp, since at q=2 the only two-point configuration up to equivalence has largest spacing 2 in a cycle of length 3.

## Counting short differences

The k gaps are distinct positive integers and sum to M. Put B=G−k+1. Their sum is at most the sum of B,…,G. More precisely the deficit relative to that sum is at least the sum of B−g over every actual gap g<B. If s(h) counts the actual gaps at most h, the deficit is consequently at least the sum of s(h) over 1≤h<B.

Suppose that every positive distance through m≤B−1 occurs as a directed difference. At each h≤m, cut at a gap greater than h. Every distance from 1 to h is the sum of a contiguous block of short gaps. The runs of short gaps together contain at most s(h)(s(h)+1)/2 such blocks. Write T_t=t(t+1)/2. It follows that

    kG ≥ M + k(k−1)/2 + Q(m),
    Q(m) = sum over 1≤h≤m of the least t with T_t≥h.

For a Singer set, M=r²+r+1 and k=r+1. The distinct-gap estimate already gives G−k≥⌊r/2⌋; all nonzero differences occur. For the Bose case, M=q²−1, k=q, and the missing nonzero residues are precisely the multiples of q+1. For q≥3 the distinct-gap bound gives G≥⌈3q/2−1/2−1/q⌉ and hence G−k≥⌊q/2⌋. Every positive distance through m=⌊q/2⌋ is available.

## The finite orders

Use n for the order r or q, and put m=⌊n/2⌋. For Singer it suffices to prove 10000Q(m)>n²+n+5001. For Bose it suffices to prove 10000Q(m)>n²−1+5000(n−1). For n≥4 the latter strictly dominates the former. At fixed m the latter right side is largest at n=2m+1, when it equals 4m²+10004m.

At m=T_t the exact value Q(T_t) is t(t+1)(2t+1)/6. Three times the margin 10000Q(T_t)−4T_t²−10004T_t equals

    t(t+1) [t(9997−3t)−10006].

For 2≤t≤3162 its bracket is positive. Indeed t(9997−3t)=(t−2)(9991−3t)+19982. Between consecutive triangular numbers Q is affine and 4m²+10004m is convex. Thus the strict inequality holds throughout each closed segment between these endpoints. Since T₂=3 and T₃₁₆₂=5000703, this covers every integer m from 3 through 5000000. The remaining m=2 has Q(2)=3 and margin 9976. For Singer orders 2 and 3, Q(1)=1 gives both strict inequalities against the Singer threshold. For Bose order 3, three distinct positive gaps sum to 8. If they were all at most 4 they would be 1,3,4. The gap 4 is forbidden modulo 8. The maximum is therefore at least 5, which suffices.

## The infinite tail

The finite ten-point argument gives the claimed strict spacing bound whenever M≤k² and M/k≥10000000. For Singer, M/k=r+1/(r+1). For Bose, M/k=q−1/q. In particular both hypotheses hold in both cases for orders at least 10000001. The finite proof includes order 10000000. The proofs join without an uncovered order. [Ten-point proof](singer-finite-ten-lag.md) · [Cyclic Sidon formulation](finite-lags-poisson-corollary.md)

The integer replay evaluates the exact counting bound at every order 2 through 10000000 for Singer and 4 through 10000000 for Bose. It also enumerates the order-three Bose sets. The Lean file supplies the endpoint polynomial, its interpolation and conversion of the short-gap counts to the claimed normalized bound. These arithmetic implications alone do not formalize the cyclic counting and ten-point arguments. [Exact replay](verify_uniform_spacing.py) · [Replay output](uniform-spacing-replay.json) · [Lean arithmetic](UniformSpacingBridge.lean)
