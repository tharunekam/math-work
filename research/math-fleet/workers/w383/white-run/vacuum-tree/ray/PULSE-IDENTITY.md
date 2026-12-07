# Rule 30 extinction gaps and finite pulses

For nonnegative integers `t`, `g`, and `w` satisfying `g + w = 2t`, the following existence statements are equivalent.

1. A nonzero bi-infinite configuration reaches all white at time `t` and has a run of at least `g` white cells immediately before a black cell.
2. An initial configuration with its leftmost black cell at the origin evolves at time `t` into a finite pulse of width at most `w`.

For the forward implication, clip the vacuum ancestor at the black cell following the gap and apply finite propagation. For the reverse implication, start with the infinite white output ray beyond the pulse. The four-state spatial inverse extends a periodic output ray of period `p` to a predecessor ray of period dividing `12p`, beginning one cell earlier. The finite-state step follows from `f^16 = f^4` for every endomap of four elements. Iterate for `t` layers to obtain a globally periodic zero ancestor whose right tail agrees with the original configuration from `w − 2t = −g`. The black at the origin guarantees a nonzero ancestor.

In the domain where the two extrema exist, the minimum pulse width equals `2t − G_t`, where `G_t` is the largest extinction gap. A uniform positive pulse expansion speed would therefore give the sought linear bound on extinction gaps. The separate source at `e674bf9709f295a92caa2c691bd0320df4755a11` gives a logarithmic saving. The exact equivalence passed the pinned Lean 4.33.1 checker. The complete run checked 27 modules and all 81 declared axiom audits. The equivalence itself uses only propext and Quot.sound. The full result is recorded in [the checker receipt](pulse-equivalence-strict.json).
