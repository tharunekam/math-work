# A308734 auxiliary proof receipt, run 6

The author of the four Lean modules independently replayed the archived receipt against the exact source bytes and the runner’s compiler output. The proof-source review by the project coordinator is separate. The replay passed with Python 3 in both standard and optimized modes.

The hosted job checked commit `22da630edb0ad5e49fe3517693910bca8e52da91` in `tharunekam/math-work`, run `47286518860`, attempt 1. Lean 4.33.1 reported compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Formal Conjectures and Mathlib commits were `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and `0df444a360eaa60ab8c11dca51a86af692955474`. The log records checksum success for the Lean release archive and Lake manifest. [Hosted job 144884383619](https://github.com/tharunekam/math-work/actions/runs/47286518860/job/144884383619)

| Module | Source bytes | Kernel axiom reports |
|---|---:|---:|
| FourAdic | 4,832 | 4 |
| WitnessCheck | 2,627 | 3 |
| PrimeSquareLift | 2,665 | 1 |
| OffsetBarrier | 6,003 | 2 |

Each module has its own matching hash and exit-zero compilation line. Each named declaration has a corresponding successful axiom audit and a distinct raw Lean report. `A308734Research.witness_iff` uses only `propext`. The other nine reports list exactly `propext`, `Classical.choice`, and `Quot.sound`. The 98,107-byte job log has SHA-256 `496f33afc9b6a16c9b80b963fb9ec66ea1037cdfc5685b7296e18237f3226a6d`. Its single timestamped Base64 payload decodes to the archived 2,531-byte receipt with SHA-256 `faf64d5017ac7b7cf1aaf1c2aba33ae113f72da88c6635e958b3d88e0775c426`.

`exists_represented_gap` proves that for every natural bound $B$ there is a represented $n>B$ congruent to 7 modulo 8 such that none of the integers from $n-B$ through $n$ is a sum of two squares. Consequently `restricted_offsets_unbounded` proves that the sum of the first two restricted squares exceeds $B$ in every six-coordinate representation of this $n$. The modules also establish four-adic descent, finite witness replay, and the local prime lifting used in the gap construction.

Sun’s statement demands a representation for **every** natural $n>1$. That statement remains open. Its registered source still produced the existing `sorry` warning. The receipt records `full_problem_proved = false` and certifies the ten auxiliary declarations.

From this directory, replay the archived evidence with `python3 verify_run6_receipt.py`.
