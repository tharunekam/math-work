# Force127 finite computation

Stock Lean 4.33.1 executed the complete checkPlan programs for both states. The outputs in order were `true`, `true`, `true` for the small Mersenne-exponent screen, the root containing 107, and the root without 107. The finite programs cover 351 and 6,754 states, respectively.

| Root | Visited states | Subtree checks in the candidate | Explicit child-list checks in the candidate |
| --- | ---: | ---: | ---: |
| With 107 | 351 | 40 | 12 |
| Without 107 | 6,754 | 892 | 201 |
| Total | 7,105 | 932 | 213 |

The 1,145 named chunk theorems in `proof-factor.lean` each use one numerical check. The 932 subtree checks replay all opcodes in their chunks. The 213 split checks compare the computed complete ordered list of children to an explicit list. The small-exponent screen adds one common numerical check. The declaration count excludes generic lemmas (including the list helper named `cons`) and the two root wrappers.

`NumericReplay.lean` extracts the child, leaf and checkPlan definitions from the candidate. It expands the Mathlib type notation ℕ to Nat and writes the natural-list product as an explicit right fold with unit 1. The bundled Lean modules suffice to run it. The `#eval` computations check forest coverage and numeric bounds. The official `OMA.solution` additionally requires the full proof of the search rules, semantic bridge, and exact imported reduction.

## Replay

The expected Lean version is `4.33.1`, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The first command suffices to execute the committed finite replay.

```sh
lean -j1 -DElab.async=false NumericReplay.lean
python3 linear_plan.py no107 W20_CHECKOUT /tmp/force127-plans
python3 linear_plan.py with107 W20_CHECKOUT /tmp/force127-plans
python3 numeric_replay.py proof-factor.lean /tmp/force127-plans /tmp/NumericReplay.lean
cmp NumericReplay.lean /tmp/NumericReplay.lean
lean -j1 -DElab.async=false /tmp/NumericReplay.lean
```

Use the W20 source checkout at commit `0d80531ab925f2e98ed29b8a102865edff64a1df` of `TharunEkam/math-work`. The original W20 sibling proof and the two state definitions are attributed in the proof file. The native witness-table generator replayed 14,115 distinct compositeness-screen inputs, with 3,142 positive inputs covered by explicit extra proper divisors.

| Artifact | SHA-256 |
| --- | --- |
| `proof-factor.lean` | `431bfcc63af1ce43de9238503f06a0174897f8757a9d2dc790d360b3a401a090` |
| `NumericReplay.lean` | `215723bfe6b7e19945f4b2a641a92ff4fd931f236c0d6824c4d0e28f7584a4f9` |
| `numeric_replay.py` | `4496aa7fe8946733cef47f12f52308afe4117c63d40cd3657fc79c7a682749c4` |
| `linear_plan.py` | `d93b1d749a4d3cea68385faab57367af6fc3cf9df6706c51afa67c48ea6b80ea` |
| `with107.plan.json.gz` | `12f891290508e19c29bf75cbc39834f098ff93773b5d44c0c407b875af7f3ebb` |
| `no107.plan.json.gz` | `954928d28bdc3e6f6bb0a9a7277424692adb91c3bd847fc13a213dc708b58389` |
| Three output lines with final newline | `36768a89e8faf166700f48bc8df99361609e43956dd7d2bffebde9439ea5033c` |

`numeric_replay.py --kernel` generates the 1,145 separate equality obligations and the small-exponent obligation with `decide +kernel`. They are additional tests of the Boolean certificate. A source-bound stock checker verdict is required for the exact theorem.

The first six chunk conditions were also submitted together to the standalone kernel. Three runs received process exit 137 before any per-condition success was recorded. They provide no successful kernel verdict for those six conditions.

The common small-exponent equality was isolated and proved with `decide +kernel` by the same Lean compiler. The run exited 0 and `#print axioms` reported `[propext, Quot.sound]`.

Fresh Lean processes then evaluated the six individual obligations separately. Each successful theorem reported exactly `[propext, Quot.sound]`.

| Candidate state | Preorder opcodes | Kernel outcome |
| --- | ---: | --- |
| sb1 | 19 | Process exited 137 |
| sb20 | 2 | Passed, exit 0 |
| sb23 | 1 | Passed, exit 0 |
| sb24 | 3 | Passed, exit 0 |
| sb27 | 1 | Passed, exit 0 |
| sb29 | 20 | Process exited 137 |
