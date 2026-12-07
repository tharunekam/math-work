# Eastern black-count certificate at 53/9

For all genuine Rule 30 trajectories and every common finite time interval, let A be the black count at z+2 and B the black count at z. Then **9A ≤ 53B + 72**.

The rank table reads the strictly eastern bits in nearest-first order. Leaf IDs are the integers 0 through 72. Each larger ID indexes its two children after subtracting 73; the root is 10815. On every compatible current/successor pair the verification establishes

    9·east2_bit + rank(next) ≤ 53·center_bit + rank(current).

The two rank evaluations advance in lockstep using Rule 30 to compute each needed successor bit. All 72,664 terminal prefix tests pass, using at most 37 eastern bits. Summing this local inequality proves the finite assertion. The stored table has 10,743 internal nodes and its validity is independent of the tool that selected the ranks. Run `node check-black-rank-53.mjs` next to its JSON file to reproduce every comparison. The earlier 185/31 table has its own generic Lean soundness gate.

The search refined the 185/31 partition only at prefix classes in recurrent components where black center ticks could occur at equality. It recomputed one-step reachable classes and integer potentials after each split. The final uncompressed partition contains 28,206 leaves and 96,256 transition triples. The slope improvement is proved by the direct finite comparison; the optimal slope is still open.
