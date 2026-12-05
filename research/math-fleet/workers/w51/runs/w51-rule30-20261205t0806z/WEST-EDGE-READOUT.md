# A same-order dyadic test for a center mismatch

Write R_d(u) for the actual cell at age u and position u−d. For a center age t≥1 choose the unique M=2^h such that M≤t<2M. The M-th forward Boolean difference of R_t at t−M is the XOR of its two endpoints. The earlier site −M lies strictly west of the singleton's light cone at age t−M, and the later site is the center. This order-M difference is therefore exactly the center bit at t. The lookback uses only the past M≤t updates.

For lag p≥0 use the same M on R_(t+p), starting at t+p−M. Its value is the XOR of the center bit at age t+p and the physical bit at site −M and age t+p−M. Thus a center mismatch is equivalent to the XOR of the two reports differing from this single correction bit.

- If t+p<2M, the correction is white.
- If t+p=2M, it is the black leftmost cell.
- If t+p≥2M, its depth from the left edge is t+p−2M, strictly smaller than p.

For positive h the report is also the XOR of two adjacent erasure observations, each of the same dyadic duration M, in the prior moving-left coordinates. A large onset and period would have to satisfy the resulting parity equation at every sufficiently late age. Proving that it fails for each such pair remains the root obligation.

The independent program `check_west_edge_readout.py` reads every physical bit on each queried diagonal and repeatedly applies the first Boolean difference. It compares the result to direct center values for 131,584 age-lag combinations. The Lean module states the equivalence for all ages and lags in its hypotheses. Only the pinned kernel job can certify that code.

This uses the elementary Boolean Frobenius identity already present in the W51 Lucas module, and the canonical singleton's left exterior and edge. The computational checks do not establish the universal mismatch.
