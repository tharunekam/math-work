# W160: direct convex deficit regions

Continuation of PR #813. Original reference pairs, graph and rounding authorship remain with W160 and the cited original contributors. This is not a whole-cell or registered-root acceptance.

For a reference half t define d_t(w)=sum_i max(t_i-w_i,0)=1/2-sum_i min(t_i,w_i). The accepted transfer bound and exact thresholds from SEPARATE-DEFICITS.md imply sparse-half existence on each usable half's region d_t(w)<=a_t. Also the sum region d_u(w)+d_v(w)<=a_u+a_v suffices even when one half is unusable (its threshold is zero). Unlike the L1 ball, the direct region need not constrain excess capacity at coordinates where no reference mass is lost.

Each d_t is convex, being a sum of maxima of affine functions. Therefore each individual usable region, and the sum region, is convex. For any polytope, one common certificate at every vertex implies coverage throughout that polytope. Different individual halves at different vertices are NOT sufficient unless a common sum certificate works. The L1 radius certificate is contained in the sum region by the prior combined-loss inequality.

Exact cross-center experiment: for all 524 distinct centers and 524 references, compute the positive-part losses and L1 numerator over the product of the two denominators. Thresholds have denominator 1000000. The 274576 ordered tests yield 966 L1 ball incidences, 1026 sum incidences, 3191 incidences in the union of usable individual half regions. Among 137026 unordered pairs of distinct centers, 274 full segments share a common L1 ball, 338 share a common sum region, 2346 share a common usable individual half region, and 2347 share at least one of the latter two types. No inference from membership of different halves of the same reference at opposite endpoints is used.

These are counts of catalogue-center segments, NOT the 1006 ten-class cells. The 991/1006 prior native baseline remains unchanged. The new result provides a direct convex certificate usable in later cell-vertex testing. The JS calculation was executed against pinned source blob 37fe5529810407acac306edff43554329c0faf57 and threshold certificate blob dda0761a74d5029a40fbfbc0f4470223a3513fcd. The standalone verifier reproduces the same calculation; hosted replay and new Lean candidates are not yet accepted.

Reproduce: node verify-convex-regions.mjs ResidualPairs.lean separate-deficits.json > replay.json; cmp replay.json convex-regions.json

ThresholdRegions.lean formalizes the scalar selection, single and paired threshold transfers, and convexity/segment criterion, using prior accepted modules. Independent owner review and exact native verification remain necessary.
