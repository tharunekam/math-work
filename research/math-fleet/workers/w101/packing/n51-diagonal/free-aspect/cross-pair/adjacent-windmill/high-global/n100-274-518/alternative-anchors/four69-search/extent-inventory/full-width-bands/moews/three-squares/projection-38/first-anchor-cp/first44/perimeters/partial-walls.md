# Row and column support in fixed-boundary searches

In a slab of constant existing occupancy, each free interval must be a sum of distinct available oblong widths. If omitting label k makes the interval width unreachable, k is required throughout the slab. For either orientation its tangential footprint fits in the free interval and its normal footprint contains the entire slab. Intersecting these origin boxes over both axes gives a necessary condition. Every pose of a small remaining box is checked against all pinned tiles. The corner search can choose either this box or a corner with fewer available poses.

The literal 376-square wall ordered 90, 91, 99, 25, 67 alone exhausts in 3,442 search nodes across all five orientations that sum to 376. A null entry in the four-wall input leaves that wall unrestricted. The receipt also records caps for the larger permutation families. The 24 positive controls recover complete boards covering 2,424,288 cells in total.

The same unrestricted extension solver tests subsets of the 18 N39 desk-note poses whose labels occur in the new 134-square inventory. Its separate replay script is in `packing/mixed-domino-contact-20261207/n39-58-134/replay-desk-poses.mjs`.
