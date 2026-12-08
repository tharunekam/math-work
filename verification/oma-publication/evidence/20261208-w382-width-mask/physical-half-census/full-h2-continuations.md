# Full H2 finite continuation verification

Every one of the 265,779 four-term-progression-free 22-point subsets of a 45-site half was checked. For each, the induced right-half constraints admit no 19-point selection. Reflection exchanges the halves, so this verifies the finite numerical assertion behind the registered H2 implication. The exhaustive search used 22,532,662 nodes. The individual 1,024-board blocks store the exact first and last integer masks, case counts, pruning counts and hardest witnesses. Native Lean acceptance remains a separate requirement.

Run `node full-h2-continuations.mjs` and compare stdout with `full-h2-continuations.json`. The `continuation.mjs` module implements the exact 23-site capacity oracle and hyperedge branching used for the rank-thirteen case. The separate rank-fourteen and rank-thirteen receipts also use an independent physical enumeration of their input sets.

The complete H1 census has 8,281,508 fixed 21-point halves. The rank-thirteen and rank-fourteen suffixes already have full opposite-half certificates. The remaining suffixes can be reproduced in 48 deterministic shards with `node h1-shard.mjs N`.
