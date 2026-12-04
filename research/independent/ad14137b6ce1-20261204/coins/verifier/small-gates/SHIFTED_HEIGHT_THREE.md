# Replacing the two largest archived height-three searches

For a genuine normalized cover of the sites `0,…,W−1`, let `C` be its finite set of selected centers and `w(x)` be the number of sites covered by a center at `−x`. Use the actual residual set `E` of sums of up to two powers through `B=2^s`, with repetition allowed. Every member is either a mask of at most two distinct powers below `B`, or `B+a` with `a` zero or a single lower power, or `2B`. The binary carry of two equal lower powers gives a single power, including `B`. Thus the displayed list is exact.

Let `D` be the set of positive differences between two distinct lower masks of size at most two. Each such mask is protected by the exclusion of rank-at-most-two rays. Distinct actual centers therefore avoid `D`. Each remaining positive difference occurs among centers in at most two unordered pairs by the denomination difference theorem.

For every integer `a`, use the sliding bin `[a,a+d−1]` in the coordinate `x=−c`. Write `k_a` for its number of selected centers and `b_a` for its largest coordinate weight. There is no fixed partition offset. Summing the bin inequalities over all starts counts each center exactly `d` times. For an unordered pair with gap `g<d`, exactly `d−g` sliding bins contain both ends. Hence, with positive integer price `p` and multiplier `m`,

```
K = 2 Σ_{1≤g<d, g∉D} (d−g)
md W ≤ md Σ_{x∈−C} w(x)
     ≤ pK + Σ_a max_{k≥0} [m b_a k − p k(k−1)/2].
```

The rightmost sum is finite because `b_a>0` at finitely many starts, and its unrestricted maximum is attained at `ceil(m b_a/p)`. Each row of the receipt demonstrates a strict opposite inequality, excluding its complete window.

## Computing the exact height histogram

Write the members of `E` in increasing order as `e_0,…,e_{n−1}`. At level `j≥1`, the set of integer coordinates with weight at least `j` is the union of intervals `[e_(i+j−1)−W+1,e_i]`, taking just the nonempty intervals. Indeed `w(x)≥j` means some `j` consecutive residuals fit in `[x,x+W−1]`. The interval endpoints are increasing in `i`. Merge overlaps and adjacent intervals. Let `A_j` be their combined integer cardinality, and `g_1,…,g_k` the strictly positive gaps between consecutive merged components.

The starts with `b_a≥j` form the left expansion of this union by `d−1`. Expanding the leftmost endpoint gives `d−1` new integers. Each inner gap of length `g` contributes exactly `min(g,d−1)`. Thus

```
N_j = A_j + d−1 + Σ_i min(g_i,d−1)
# {a : b_a=j} = N_j−N_(j+1).
```

Use `N_j=0` for an empty level. This calculation gives exactly the same maxima as explicitly visiting every integer bin start.

## Scope and suffix comparison

The new rows cover dimensions 17 through 26. The original exhaustive widths through 16 and all original bounds from 27 onward are retained for this comparison. Recalculate every suffix by adding `(W+2)/2^s` to the following suffix. The two-sided exact comparisons for every published height-three suffix appear under `suffixes` in `shifted-height-three-receipt.json`, and every new bound is at most its archived counterpart. For example, rooms at dimensions 17, 18, and 19 fall from approximately 0.116454, 0.115340, and 0.114722 to 0.085051, 0.051215, and 0.029681. The full room from dimension seven falls from 0.482391 to 0.450988 (rounded upward). Every existing downstream budget using the old height-three rooms therefore continues to hold.

This independently executable integer proof removes the archived 4,664,565- and 56,655,890-node searches. The exact level-histogram and the finite price computations still require Lean integration. The largest retained search at present has 563,736 nodes at dimension 16.
