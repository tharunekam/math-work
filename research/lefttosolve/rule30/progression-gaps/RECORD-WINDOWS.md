# Consecutive disagreements and translated tests

Let G(h) be first-wrap agreement for the singleton on the line and on the ring of circumference 2h, observed at time 2h. For the genuine singleton let e(s) be the smallest j≥0 for which the right-front bit at site j differs between times 0 and 2^s. Here the front bit at offset j and time t is the value of the line at (t,t−j).

## Consecutive half-sizes

For sufficiently large N, every interval of N consecutive nonnegative half-sizes contains at least

**log₂ N − O(log* log N)**

consecutive first-wrap disagreements. The implied constant is absolute. The logarithmic coefficient follows from two existing checked results and does not require a new estimate on the singleton center density.

For an exact integer length use T₀=265 and Tₙ₊₁=Tₙ+2^(Tₙ−1). Put s=⌊log₂ N⌋−1, let n be the least index with s<Tₙ, and take L=⌊(2s+7−n)/2⌋. These choices work for N≥1024. The existing singleton frontier estimate gives 2s+7≤e(s)+n. In its Lean source the earliest differing site is selected by a least-site characterization. The record in the first-wrap source is selected by bounded search through 2·2^s. The two are equal because they use the same right-front coordinate t−j, both return every earlier position, and both change their selected bit. The singleton’s leftmost black bit at time 2^s ensures that the bounded search includes a change. [Frontier estimate and native receipt](https://github.com/tharunekam/math-work/tree/f025d48211b9369c8e20ca6bddd858ba69f55b86/research/math-fleet/workers/w383/temporal-dyadic/edges/record-frontier) · [First-wrap record definition](../first-wrap/DyadicCoordinates.lean)

The previously checked interval test gives the following exact statement. If M is divisible by 2^s, M≥2L, and 2L≤e(s), every G(M−t) fails for 1≤t≤L. Indeed h=M−t is at least t, and h+t=M. In a window [a,a+N−1] choose M to be the first multiple of 2^s at least a+L. Since 2^s≤N/2 and L≤s+3≤2^(s−1), M≥2L and the entire interval [M−L,M−1] lies in the given window. Finally Tₙ₊₁−2≥2^(Tₙ−2), so the number of threshold crossings up to s is O(log* s). [Checked first-wrap interval lemma](../first-wrap/PredecessorGaps.lean)

## Genuine circumferences and signed center sums

In every interval of N≥2050 consecutive nonnegative circumferences, let M=⌊(N−2)/2⌋ and use the preceding bound L at half-size window length M. The interval contains **2L+1 consecutive circumferences** at which the true line and ring center bits are opposite. Thus the guaranteed contiguous length in circumference units is **2 log₂ N − O(log* log N)**.

Indeed, for an interval starting at a, the M half-sizes starting at ⌈(a+1)/2⌉ have both neighboring odd circumferences in the interval. Choose a consecutive disagreement block b,…,b+L−1 among them. Every even circumference 2b,…,2b+2L−2 in this block has opposite center bits at its first wrap. Every odd circumference has opposite bits by the singleton ballistic boundary test. The consecutive block therefore extends from 2b−1 through 2b+2L−1 inclusively. With black scored +1 and white −1, the sum of the line scores equals the negative of the sum of the ring scores on every subinterval of this block. This transfer leaves the mean of either score sequence open.

## A common class for every offset in a finite interval

Fix D,r≥0. Let K=2^r, choose a positive odd u, and start at a≥D+K. Suppose s≥r and 2(D+K)≤e(s). Then some j<2^(s−r) satisfies, for every c≥0 and every 0≤z≤D,

**G(a + (j+c·2^(s−r)) K u + z) fails.**

Choose t in [D+1,D+K] with a+t divisible by K. Since u is odd, there is a j in the claimed range with a+t+jKu divisible by 2^s. For each c and z, the half-size h=a+(j+c·2^(s−r))Ku+z obeys h+(t−z)≡0 modulo 2^s, with 1≤t−z≤D+K≤h. The checked record test applies to every z at once.

For an explicit choice let B=D+2^r, choose the least n for which s=max(9,B+n) is less than Tₙ, and use that s. It is at least r, and 2s+7−n≥2B. Because Tₙ−n grows at least as fast as a fixed tower of twos, this gives s=B+O(log* B) for B→∞. In the range 12≤B≤267 one can simply take s=B−3. For example, when r=8 and D=0 the resulting index period is at most 2^245, compared with 2^503 from the general prefix-period estimate. For offsets of bounded diameter this bound avoids iterating one separate refinement for each offset. The earlier number-of-offsets bound still applies when the offsets themselves are very far apart.

The presence of these disagreement intervals leaves open the limiting density of agreements. The source and checked statements on which this deduction depends are linked above. The script `node record-intervals.js` checks the finite arithmetic and independently evolves the first right-front bits at dyadic times.

## Native proof sources

`RecordWindows.lean` states the equality of the two record definitions, the integer lower bound on returned-prefix length, the consecutive-disagreement window and the common class for any bounded span of offsets. The separate [native Lean 4.33.1 replay](https://github.com/tharunekam/math-work/actions/runs/47916391851) rebuilds both source families from immutable revision pins and records each axiom audit. To reproduce it, run the following from the repository root with that toolchain on PATH.

```sh
git worktree add --detach ../w383-frontier-proof ddce95df08755d61d751c30e130c0ab7dc3692a5
python3 research/lefttosolve/rule30/progression-gaps/check-record-windows.py . ../w383-frontier-proof record-windows-receipt.json
```
