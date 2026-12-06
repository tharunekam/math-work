# Bilateral excursions at the original integer radii

Write G(n)=|A∩[1,n]|/n^(1/3). For a positive integer D, threshold ε>0, and cutoff N, say that two runs occur if there are q∈{2,3} and integers x,y∈[N/D,DN] such that for every integer 0≤h≤N/D,

- G(q(x+h))−G(x+h)≥ε, and
- G(q(y+h))−G(y+h)≤−ε.

The same ordinary multiplier q works for every point in both runs. Every B₃ set satisfies: for each integer P≥1, there are D≥1 and ε>0, independent of the set, such that two runs occur at every N≥D with P G(N)≥1. Both the starts and the lengths are measured in the original integer radius. This strengthens a cube-scale drift statement in two ways. The multipliers are 2 and 3 on the physical radius, and the runs contain every integer in a whole interval.

To see this, telescope a raw-cube excursion under q³ into the three steps at x,qx,q²x. One step retains one third of its signed amplitude. The negative excursion can choose a different step but keeps the same prime. The B₃ occupancy estimate for every translated interval of length h, O(h^(1/3)+1), then bounds the oscillation of either normalized endpoint under a relative change up to k^(−3) by 12/k. Finally a general dense integer cutoff has a comparable dense ceiling cube. These arguments are in PhysicalCountModulus, PhysicalDriftIntervals and PhysicalDenseCutoff.

Conversely, at a cutoff M between 3DN and 6DN, even the positive run forces G(M)≥ε/(6D²), by monotonicity of the numerator and comparison of cube roots. This gives the exact equivalence in PhysicalBlockCriterion.liminf_iff: the original normalized count has lower limit zero if and only if for every D and ε, arbitrarily large N omit these two runs. Absence of the two runs can depend on N. Establishing such absent cutoffs unconditionally remains the original mathematical obstruction. The Lean modules are source checkpoints awaiting the pinned aggregate checker.
