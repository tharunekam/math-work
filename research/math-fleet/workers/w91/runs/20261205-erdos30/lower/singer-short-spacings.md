# A finite bound for the longest spacing of every cyclic perfect difference set

Let a cyclic perfect difference set have k=r+1 marks modulo v=r²+r+1. Each nonzero residue occurs exactly once as a directed difference of two marks. Write G for the greatest distance from one mark to the next, including the spacing across the cut in the circle. Set m=⌊r/2⌋, T_j=j(j+1)/2, and let j be the largest integer with T_j≤m. Define

    Q(m) = j(j+1)(2j+1)/6 + (j+1)(m−T_j).
    G ≥ ceil((v + r(r+1)/2 + Q(m))/(r+1)).

This exact bound gives G≥3r/2+√r/3−O(1). For every prime power r the Singer construction supplies such a set. Cutting inside its longest spacing gives r+1 Sidon marks in an interval of v−G+1 integers. The ordinary interval difference between any two marks maps to their cyclic difference.

## Counting short consecutive sums

The k positive consecutive spacings are distinct and sum to v. The largest possible sum of k distinct positive integers bounded by G is kG−k(k−1)/2. Hence G≥3r/2+1/k. If B=G−k+1 then B−1≥⌊r/2⌋.

For an integer 1≤h<B let s(h) count spacings at most h. Every directed distance d between 1 and h is a sum of consecutive positive spacings. All spacings in that sum are at most h. Cut at a spacing greater than h and split the short spacings into their maximal runs. A run of length l has l(l+1)/2 nonempty consecutive subruns. Adding over runs gives at most s(h)(s(h)+1)/2 potential sums, hence at least h requires s(h)≥min{t:T_t≥h}.

Compare the actual spacing set with the k largest possible spacings B through G. A chosen gap g<B replaces an integer at least B, giving a loss at least B−g. Summing these losses yields

    kG−k(k−1)/2−v ≥ Σ_{h=1}^{B−1}s(h) ≥ Σ_{h=1}^m min{t:T_t≥h}=Q(m).

The final sum counts t once for each h in (T_{t−1},T_t]. This proves the exact bound. Using min{t:T_t≥h}≥√(2h)−1/2 and comparing with the integral of √(2x) from 0 to m gives Q(m)≥(2√2/3)m^(3/2)−m/2 and the claimed square-root term.

The checker enumerates every normalized cyclic perfect difference set of orders 2, 3, 4 and 5. It also constructs examples at ten prime orders up to 199 and checks every directed difference. The nontrivial square-root term concerns the guaranteed spacing for each set, independently of its choice or dilation. [Verification source](verify_singer_spacings.py) · [Exact output](singer-spacings-replay.json)

Singer's construction and the use of large spacings to obtain interval Sidon sets are classical. Ruzsa discusses this construction and the conjectural logarithmic growth of the largest normalized gap. [Ruzsa, Sidon sets from Erdős and Turán to yesterday](https://doi.org/10.1112/jlms.70702)
