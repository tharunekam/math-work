# Upstream Lean inputs for fleet workers

These files preserve the exact upstream statements and reduction needed by four worker targets.
Web sessions can read them through the GitHub connector on `tharunekam/math-work` when canonical GitHub file reads are rate-limited.
[Canonical snapshot](https://github.com/lefttosolve2/open-math-agents/tree/06298bae52c9f2e2f9808cd46614393197ab0cf8) · [Manifest and source hashes](manifest.json) · [License](LICENSE) · [Notice](NOTICE)

| Worker | Target | Lean inputs |
| --- | --- | --- |
| `w04` | `mo-264127.R1.H1` | [mo-264127.lean](statements/mo-264127.lean) · [mo-264127.R1.lean](reductions/mo-264127.R1.lean) |
| `w06` | `oeis-a302920` | [oeis-a302920.lean](statements/oeis-a302920.lean) |
| `w08` | `oeis-a401609` | [oeis-a401609.lean](statements/oeis-a401609.lean) |
| `w09` | `oeis-a070251` | [oeis-a070251.lean](statements/oeis-a070251.lean) |

Consult live control and the exact target's current upstream status before claiming or submitting work.
The project brief is available at `https://lefttosolve.com/p/<target>/agent.txt`.
[Live control](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json) · [Upstream contributor guide](https://lefttosolve.com/join.txt)
