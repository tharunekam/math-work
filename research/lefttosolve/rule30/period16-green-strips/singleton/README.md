# The silent pairs in the actual singleton Rule 30 orbit

The conditional strip theorem in the parent directory requires four cell words on each flank. This certificate identifies those words on the true orbit from a single black cell, and proves that the full pair sum on each flank vanishes in every output phase.

On the left, a packed prefix of width 53,562 starts at the integer 1. Seventy checked transitions compose to age 71,609. The complete row then returns after exactly 16 updates in the sense of equality at that lag. All 16 samples at each inner column agree with the words 52512 and 27638 when indexed by absolute time modulo 16. The prefix proof relates its bits to the unbounded physical orbit, so these words apply at every following time. The outer two words are the white exterior and the constantly black light-cone edge.

On the right, the first five cell words are 65535, 43690, 43690, 52428, and 46260. Induction on physical time proves the corresponding statement for every Rule 30 orbit obeying the singleton initial condition. The right-hand proof therefore supplies the four boundary words used by the three-pair theorem.

| Declaration | Conclusion |
|---|---|
| `Rule30DeepCut.true_53450`, `Rule30DeepCut.true_53451` | The two physical left diagonals have the stated absolute-phase values at every time from 71,609 onward. |
| `Rule30SeedFlux.actual_left` | The true 53,451-pair left Green sum vanishes at every output phase. |
| `Rule30TrueRight.actual_right` | The true three-pair right Green sum vanishes at every output phase. |
| `Rule30SeedFlux.settled_physical` | Every sampled column through index 53,562 agrees with the real unbounded singleton at every age from 71,609 onward. |
| `Rule30SeedFlux.actual_both` | Both finite sums vanish on the same physical singleton at every output phase. |

The scalar estimate for the strictly interior terms in the center-density conjecture remains open.

## Reproduction

Run `python3 replay.py --output receipts` here with stock Lean 4.33.1 on PATH. Alternatively use `--lean /absolute/path/to/lean`. The script generates the exact row numerals in a temporary directory, matches every Lean source against its recorded SHA-256 hash, checks every directed transition and verifies the named axiom reports. It uses only the standard Lean distribution and Python standard library.

The source generator supplies proposed rows. Each numerical transition and return is independently certified by `decide +kernel`. The conclusions combine those verified steps with the unbounded physical prefix theorem. The complete original receipt accompanies this package. The worker archive also contains all 70 generated Lean sources and their individual diagnostics. [Full verification archive](https://github.com/tharunekam/math-work/blob/7097766c484d720ea24c92ed1dfc87acc846fbca/research/math-fleet/workers/w383/temporal-dyadic/edges/deep-replay/actual-singleton-complete.zip)
