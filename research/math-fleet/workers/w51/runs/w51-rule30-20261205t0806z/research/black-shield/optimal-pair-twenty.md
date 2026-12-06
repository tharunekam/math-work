# A sharp coefficient for twenty retained cells

The moving white-black pair has an abstract waiting-time coefficient of 17/2 when twenty current eastern cells are retained. The score ranges from zero through six. For each sampled word the candidate inequality is `2d + V(next) ≤ 17 + V(current)`. The finite graph construction checks 164,364,288 reset computations and decodes the resulting 3,684-node decision diagram on every one of its 1,048,576 inputs.

A matching four-edge abstract cycle has delays 9, 8, 9, 8. Its four twenty-bit states and exterior completions are recorded in the data file. Any integer potential satisfying the inequality for all twenty-bit abstract transitions therefore requires average cost at least 17/2. Physical trajectories have additional compatibility constraints between successive exterior values.

The candidate upper bound on arrival after `n` pairs is `floor((17n+6)/2)` ticks. The resulting proposed singleton period exclusion requires a terminal black run `r < P` with `13P+72 ≤ 21r`. The integration and concrete finite upper certificate are pending pinned-kernel verification. The equality of the four individual transitions has also been independently replayed with unbounded arithmetic.

Run `node optimal-pair-twenty.mjs W51BlackPairDelay.lean` to reconstruct the graph, cycle, full unbounded transition replay and endpoint arithmetic.
