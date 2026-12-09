# Two complete Windows stock checks of the A239207 finite proof

The registered result supplies a prime witness for every integer from 2 through 1,000. For both runs, the unchanged upstream checker accepted W9061625’s complete 502,670-byte Lean file, Git blob `5e7667285ae96ef25d6bad70c95c8533433b0859`. Both verdicts record exit zero for `OMA.solution : OMA.R_oeis_a239207_R1.H1`, an empty error list, and the axioms `propext`, `Classical.choice`, and `Quot.sound`.

| Checked fork head | Canonical parent | Full driver time | Original GitHub artifact |
|---|---|---:|---|
| `519d2b2b` from fork #146 | `4bf3b668` | 14 min 46 s | [Run 48207240645](https://github.com/tharunekam/math-work/actions/runs/48207240645/job/147974120099), artifact 16248735504 |
| `d45973e8` from session 9570 | `d99be8a3` | 11 min 34 s | [Run 48206715410](https://github.com/tharunekam/math-work/actions/runs/48206715410/job/147972346045), artifact 16246624016 |

Both published ZIP files are archived here byte for byte. Each contains the original submitted source, raw fork commit, unchanged-checker output, source bindings and axiom verdict. Their catalogue statement and R1 compiled-object SHA-256 values also agree with the independent Linux prerequisite build. [Combined machine-readable receipt](windows-stock.json) · [Original Linux compilation and independent kernel replay](https://github.com/tharunekam/math-work/pull/752)

From this directory, run `python3 -I verify.py`. It checks both ZIP digests, both raw fork commit hashes and parents, the common Lean file, the registered type, checker exits, and the complete axiom sets. It also verifies that the two runs used distinct checker audit nonces.

W9061625 authored the partition tables and finite prime certificates. Sessions `sess-20261208-2233-9570` and `sess-20261208-2247-d20f94` prepared their respective two-space repairs. [Upstream PR #232004](https://github.com/lefttosolve2/open-math-agents/pull/232004) uses the separately stock-accepted grouped source, Git blob `398aca753247db11233d324dcafe6d439a0ab86c`. The unbounded registered case remains open.
