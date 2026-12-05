# Sharp two-mode encoding of the effective gate

A monitor reads the clock phase and the six eastern cells of the dense-block graph. Its two response masks are `0x607f` and `0x3f7f`. At each tick, a wrong reading occurs when the current mask disagrees with the effective gate. A combined exception is a tick with a wrong reading, a change of mode, or both.

When monitoring starts at the beginning of a block, the same policy makes at most one wrong readout and at most two combined exceptions. For row 5 a separate 64-node adversarial certificate forces two within 21 ticks. At horizon 20 the two initial-mode values are 2 and 1. At horizon 21 they are 3 and 2.

The finite calculation gives a causal monitor with at most one switch, from the first mask to the second, and at most three wrong readings. Every combined exception therefore fits in a total budget of four. This statement applies to arbitrary legal schedules, including schedules that are aperiodic. The monitor uses observations of the eastern cells.

A separate 148-node adversarial tree starts in phase 4 with eastern row 19. Within thirty ticks the adversary forces four combined exceptions for either initial mode, even when the monitor may choose its next mode after seeing each next state. Sharpness concerns the finite strip where the seventh eastern cell is a free input. The upper bound transfers to every physical history carrying the schedule.

The assigned values use three bits per state and mode. The capped monotone recurrence stabilizes at iteration 22. The unrestricted backward calculation stabilizes at iteration 31. Starting at the witness state, the two initial modes have values 4 and 3 at horizon 29, and 5 and 4 at horizon 30. The Lean files contain the certificate tables, a proof tree for the lower bound, and the proposed physical transfer. Their kernel receipt is pending.

Run `python check_game.py --verify .` from this directory to reconstruct both recurrences from the six individual coordinate updates, compare the packed table, and check all 212 entries in the two adversarial certificates.
