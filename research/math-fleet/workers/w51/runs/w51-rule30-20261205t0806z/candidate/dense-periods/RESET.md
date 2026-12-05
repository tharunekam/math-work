# Single-observation gate prediction

The input consists of one of 15 legal block-clock phases and the first six eastern cells. The next phase and the seventh eastern cell are independent controls at every step. A disagreement means that the effective gate (the center or the first eastern cell) differs from the bit prescribed by the chosen phase mask.

Of the 960 states, 493 force the primary mask `0x3f7f` for every future tick and every legal continuation. From any of the other 467 states, a continuation reaches a disagreement in at most 13 ticks. No state forces the secondary mask `0x607f` forever. A disagreement with it is reachable within ten ticks from every state.

At the start of a complete block, 57 of the 64 eastern rows force the primary mask forever. Rows 28, 44, and 60 have earliest possible disagreement at tick seven. Rows 5, 19, 37, and 51 have earliest possible disagreement at tick eight. The row number encodes the first eastern cell as the least significant bit.

`W51DenseReset.lean` contains all 1,920 distance labels and proves their semantics by a lower bound for every path and an optimal continuation for every finite distance. `W51DenseResetPhysical.lean` transfers the universal agreements to actual Rule 30 histories. The existential witnesses use the free seventh cell of the finite-strip model. The physical transfer claims only the universal direction.

Run `python3 check_reset.py --verify W51DenseReset.lean` to compute both tables from six individual coordinate updates by a reverse breadth-first search. A second forward shortest-distance recurrence agrees on every state. All published Lean statements in this checkpoint are candidates awaiting their stock-kernel receipt. The singleton center conjecture remains open.
