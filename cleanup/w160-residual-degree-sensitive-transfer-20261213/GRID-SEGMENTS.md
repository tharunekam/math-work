# W160: exact dyadic joining points in convex deficit regions

Continuation of PR #813. Original reference pairs, graph and rounding constructions remain credited to W160 and original contributors as in README.md. No whole-cell or root claim.

For a fixed reference half (or paired sum), let F(lambda) be the direct positive-part deficit at the interpolated capacity. F is convex; if F(0)<=q then its sublevel set in [0,1] is a closed initial interval. On the grid lambda=s/256, binary search finds its largest grid index. A second certificate containing the opposite endpoint has an analogous initial interval in reversed coordinates. If the two indices sum to at least 256 then the two intervals cover the entire real segment. This is not just coverage of grid samples: convexity proves every real intermediate point is covered. In particular the common join s/256 can be independently checked against both original deficit inequalities.

Unlike the previous chord lower bound, the direct piecewise-affine loss exploits cancellation of signed coordinate differences at interior points. For reference denominator n and endpoint denominators m,l, write A_h=(t_h*m-w_j,h*n)*l and B_h=(t_h*l-w_k,h*n)*m, where t_h and w numerators are integers. The exact test is sum max(0,(256-s)*A_h+s*B_h) <= floor(q_units*n*m*l*256/1000000). Here n,m,l<=10400, and 2*256*10400^3<2^53, so signed integer interpolation and positive-part sums fit exactly in IEEE-754 integer arithmetic. The floor is computed with BigInt; all new joining points are checked independently via direct rational BigInt capacity numerators. Both endpoint memberships are checked with BigInt. The test may miss interior-only certificates, or joins narrower than a grid interval.

## Exact computation

Pinned input blobs: ResidualPairs.lean 37fe5529810407acac306edff43554329c0faf57; separate-deficits.json dda0761a74d5029a40fbfbc0f4470223a3513fcd. Standalone script committed at 68f717ba9bfa17de9b11a16dc9cce67dd27442dc; readback blob 531cd7d3c9640042927afb66b68843b920f2ff3b. Its census function was executed against those exact input bytes before commit. Standalone Node/hosted replay of this new file is not yet established.

- 524 centers, 1566 usable certificates, 137026 unordered distinct-center segments.
- 2347 common certificates and 1100 additional chord joins reproduced.
- 1843 additional dyadic joins (each verified with direct BigInt inequalities).
- 5290 total, 131736 not certified by this sufficient test.

Run: node verify-grid-segments.mjs ResidualPairs.lean separate-deficits.json witnesses.json

## Previous hosted receipt

Exact head d7590c445e39d6d442515a23cf8cf76b88956145, run 49077339831, job 150964265682, success. Standalone Node chord replay printed common 2347, split 1100, covered 3447, uncovered 133579. Compiler log printed all 17 previous axiom reports, each [propext, Classical.choice, Quot.sound]. Artifact upload digest 46f075114e7df653329cb90f0f82f2e45270d76ceb84a7cbdd0abecbe2343e35; ZIP not extracted. This does not prove the new grid census in Lean.

Owner review and integration required. Whole-cell baseline remains 991/1006.
