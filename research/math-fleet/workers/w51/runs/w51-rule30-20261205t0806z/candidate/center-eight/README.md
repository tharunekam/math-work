# Eight-reading center deadline

The latest admissible observation at the physical singleton center first appears at age 101072. The last eight readings are 00000001 in chronological order and the eastern output is black. The other diagonal continuation, 00000000 followed by eastern white, first appears at age 101071.

The lower bound follows from a one-tick identity of Rule 30. The next east equals the current center if and only if both current eastern cells are white. For any fixed previous word, the two diagonal continuations with final center/east values 00 and 11 therefore require two distinct earlier times with a white eastern neighbor. Applied to the seven-white word whose first such time is 101070, observing both children requires at least two additional ticks.

The upper certificate uses 448 already represented physical rows at ages up to 3934 and 58 reads from existing seven-bit checkpoints. It adds 512 compact witness records, including six unused slots for forbidden pairs. No new large spacetime-row table is needed. Run `python3 verify.py .` from this directory to reproduce the observation counts and both last ages. The initial hosted target checks the closed numerical witness pages independently of the seven-bit arithmetic and physical interpretation. The final target is W51CenterEightResult. The center aperiodicity conjecture remains open.
