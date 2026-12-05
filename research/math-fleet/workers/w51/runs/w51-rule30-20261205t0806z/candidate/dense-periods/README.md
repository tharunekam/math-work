# Periodic centers with dense blocks

A block consists of at least seven consecutive black ticks, then four or at least six white ticks, then black and white. The lengths of the black and white runs may vary separately at each new block. A fifteen-phase graph tracks these choices, including repeated black or white holding phases.

The six eastern cells and fifteen clock phases give 960 states and 2,304 boundary choices. There are 1,728 distinct edges. The two recurrent components have 277 and 26 vertices. On each component and each visited phase, the effective gate is fixed. The two gate masks are `0x3f7f` and `0x607f`. The maximum rank is 32.

The physical proof derives all six updates from the actual Rule 30 recurrence, with either possible seventh eastern cell at every tick. Stabilization of the rank would make a periodic center's gate periodic. The western neighbor would then repeat as well, contradicting the expanding edge of the singleton. The table and physical theorem await the stock kernel receipt. A separate module develops a budget of 32 exceptional ticks for a schedule that may itself be aperiodic.

Morpholib's October 20 submission gives the gate argument and a run family with at least nine leading black ticks. Some earlier eight-black families require odd white runs. The condition analyzed here allows seven black ticks, includes even white runs, and permits these cases in a single periodic schedule. [Pinned submission](https://github.com/fractastical/morpholib/blob/d699b9617a29e3f0107c2b3f52c1398ccbabbf48/docs/RULE30_PRIZE_SUBMISSION.md)

The general center-column conjecture remains open.
