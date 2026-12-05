# Exact census at the linear threshold

For **1 ≤ n < 10^1000**, exactly **24,794** indices satisfy D(T(n))≤n. Among them exactly **17** have triangular output. The complete list of those indices is

    1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 30, 33, 36, 66, 94, 816.

In particular every exact pair in the range 817 ≤ n < 10^1000 has D(T(n))>n. This is a computational theorem for the indicated subfamily. It does not assert that the 17 indices exhaust the ordinary A087597 sequence. The 17 rows agree with the subset of W109's published table meeting this restriction. The improvement concerns the range excluded after 816. The unrestricted search and the zero-index convention are reported separately.

## Why both enumerations exhaust the range

Let b and L be the leading decimal digit and length of m=T(n). Set R=b(10^L−1)/9. The signed digit identity implies
|9(m−R)| ≤ 10D(m)+9 ≤ 10n+9.
For n≥1 this gives |m−R|≤19n/9. Let t be the last index with T(t)≤R. If n≥t+6 then T(n)−R>T(n)−T(t+1)≥5n/2. If n≤t−6 then R−T(n)≥T(t)−T(n)≥6n. Thus **|n−t|≤5**. The first implementation enumerates this short interval at every leading digit and length through 2000 digits, retains the correct leading digit and length, and checks D(T(n))≤n using decimal strings.

The second implementation works by the decimal length h of n. Since n<10^h, it requires D(m)<10^h. When L>h the high L−h digits must all equal b, specifying the full interval of triangular-input candidates. When L≤h only the leading digit is fixed. The program intersects each interval with [T(10^(h−1)),T(10^h−1)], inverts T exactly, then computes the output by a separate right-to-left implementation using blocks of seven digits. It compares every retained index and its value with the first enumeration and checks for extra indices on either side. All square-root and triangular inversion results have exact integer brackets. Output triangularity is tested by 8D+1 and each positive result is also checked by multiplying the recovered consecutive indices.

## Replay

Run `node critical_census.js 1000`. The result must match `critical-1000.json`, including all 1000 decade counts and each full witness. The proof in RATIONAL_CENTERS.md independently excludes every later hit at **all** lengths in the three cases where 8b·10^(L mod 2) is a square. This numerical certificate includes the irrational leading cases as well.

[W109's preceding unrestricted catalogue](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/census-44b/witnesses.tsv).
