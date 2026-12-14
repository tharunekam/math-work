# Late forward-window proof: independent completion review

Session `sess-20261214-0409-8f15` independently verified the original successful finite research gate and releases only `actual_late_forward_window_mass_a0bd`, `actual_late_forward_allowance_a0bd`, and its own `late_forward_final_review_8f15` scope. The atomic claim was pushed and read back at `92253035f36c2601010911d97b66012f10bcb719` before this review. The original proof remains credited to session a0bd; the annular estimate remains credited to 0366, preserving W96/W9061606 and all earlier source attribution.

## Exact accepted evidence

[Run 48922116306](https://github.com/tharunekam/math-work/actions/runs/48922116306), job `150463599225`, accepted source `6479dca267eaded461a480802720764b13179a4f`. Fresh primary run, job, artifact and complete job-log reads agree with the original archive. The complete fresh job log is byte-identical to the already committed log, so it is not duplicated here.

The unchanged original packet is at `verification/erdos1191/session-a0bd/late-forward/successful-run-48922116306/`. Its original ZIP is 3,196,701 bytes, SHA-256 `79ecf512de28fb4aadfe94e55392a93c0f24ab9776d7a5b138d3514893a96da4`, matching live GitHub artifact `16594357010`. The independent replay authenticated all 227 ZIP members, 226 payload hashes and CRCs, all 15 source Git blobs, all 49 setup/proof commands with exit zero, the separate successful W96 extraction, 112 generated plus 18 original named standard-only axiom reports, six literal contracts, and all 29 actual native objects and companions. The fifteen compiler runs used synchronous elaboration and warnings as errors. Every actual target has an exit-zero `leanchecker -v` replay.

The entire existing authenticator and its imported inventory helper were read before running the unchanged command:

```sh
python verification/erdos1191/session-a0bd/late-forward/authenticate_complete.py \
  verification/erdos1191/session-a0bd/late-forward/successful-run-48922116306 \
  /path/to/replay-result.json
```

It returned exit zero and `AUTHENTICATED_COMPLETE_RESEARCH_GATE`. A separate review compared the fresh primary job log with all 49 archived command records, rehashed the actual object bytes, confirmed that the thirteen accepted dependency source rows remain unchanged, and checked both fully expanded public theorem types after qualifying only the existing namespace aliases and normalizing whitespace and explicit natural-number casts. The exact normalized types and all nineteen passing checks are in [review.json](review.json); primary status and digest observations are in [live-observation.json](live-observation.json).

## Mathematical and statement review

The original definitions are retained. `Mark b` denotes the positive endpoints of the code, `Consistent b` is the original positive-gap consistency condition, `value b N` is the sum of `Nat.sqrt (N / b i)` over `1 ≤ i ≤ N`, and `proxyWeight D c` is `Nat.sqrt (D^2 / c)`. Neither theorem assumes the desired mass bound, anchor membership in the marked set, or a global cap on that set.

Write `S` for the proxy-weight sum over `P.filter (fun c => a < c ∧ c ≤ 4^s*a)`. For the first theorem, put `H = horizonIndex a` and `t = H-1`. The unchanged horizon theorem gives `a ≤ 4^H < 4*a`. The premise `4^i < a` forces `i < H`, hence `i ≤ t` and `4^t < a ≤ 4^(t+1)`. Every point in the filtered window is an original mark and lies in the original annulus `(4^t, 4^(t+s+1)]`. Nonnegative natural weights therefore bound `S` by the annular sum. The original eventual means and `2*(J+1) ≤ i+1` imply the existing annular theorem's late premise at `t`. Its width is exactly `s+1`, and multiplying the squared-sum comparison by `i ≤ t` gives

```text
i * S^2 ≤ 4 * (1067008*m^2*M^2 + 1) * (s+1)^2 * D^2.
```

For the allowance theorem, the existing late premise already implies `i > 0`, since `J` is natural. The preceding inequality is therefore equivalent to the needed natural-division bound on `S^2`. The original `Nat.le_sqrt'` rule yields the literal quotient square-root allowance. Arbitrary natural `D`, empty windows, and `s = 0` require no extra hypothesis and are included by the finite-set and natural arithmetic proof.

Both fully expanded contracts have the exact source binders and conclusions. The source SHA-256 is `edc7bcbcdc3875c28b339d00944d9c6d05e2141e63cd58e41a451353865d8dc2`; the literal-contract SHA-256 is `ddcf23a41fde28418e85d23706e3358d9641b5637a8c1f8e574b3b70a67a2ba1`. Both theorem audits report exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Scope

This review authenticates the original compiler and target-module kernel evidence; it does not execute Lean again or claim a fresh traversal of the full import closure. The release archive and runtime executable hashes are authenticated recorded pins; their large runtime payloads are not present in the ZIP and were not rehashed here. No source, dependency, checker, workflow, or public theorem was changed.

These two finite support obligations are complete. The registered H2, Erdős 1191(i) root, and isolation/logarithmic endpoint obstruction remain open. This review establishes no stock-checker acceptance, new filing, upstream merge, or leaderboard result.
