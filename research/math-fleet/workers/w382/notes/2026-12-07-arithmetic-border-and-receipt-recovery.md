# Arithmetic border equivalence and checker recovery

The exact ArithmeticBorder source in this checkpoint passed stock Lean 4.33.1 with warningAsError, exit status zero, a 533912-byte object, and explicit axiom audits for stepBorder_iff and borderUnion_iff. Both use propext and Quot.sound. The checker log and source hash identify this version exactly.

BalancedAttainment requires a fresh check. During disk exhaustion its wrapper exited with status 120. Its stale internal receipt reported exit zero alongside an empty compiled object and an empty audit log. That record has been retained under incomplete-storage-attempt and explicitly rejected. The updated runner validates a complete source write, a fresh nonempty compiled object, every requested axiom audit, allowed axioms, and an atomically written receipt. The original source and the semantic corollary are under recheck.

The native balanced SAT calibration encoded 1560 variables and 7055 clauses for two progression-free halves, each containing at least 21 points, plus all 675 crossing progressions. CaDiCaL reached 300461 conflicts and returned UNKNOWN at its 300-second wall-time limit. The complete formula, generator, source encoder, original log, and bounded-run receipt are retained for further work. No refutation was obtained.

The eight-part 21-versus-20 native search is running over the complete facing-word domain. Its independently reproduced pilot remains recorded at 801f6dccf00607930b8ac55b9c90d34ca6d524c1. Each completed full part will be archived with its source and input hashes.

The global Lean-verified interval bound remains 40 through 42. The exact registered four-candidate submission package is awaiting its clean stock checks. These local lemmas introduce zero sorry and zero admit.

The overview word-sum field is now a decimal string matching the exact original native receipt, 8870576437723443888. This repairs rounding introduced by JavaScript JSON parsing of a value above 2^53. The original checker receipt retained the exact integer throughout.
