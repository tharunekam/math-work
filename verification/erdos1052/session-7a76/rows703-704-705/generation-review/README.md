# Exact rows 703, 704 and 705: generation-control adaptation

Session: `sess-20261214-0603-7a76`.

The five generation controls adapt the accepted rows 679/681 pipeline only for the
three original finite obligations claimed at
`fa6d47d0b10be51f8057bf99f62a86647745c670`. Independent literal contracts are
frozen separately at `39878865056331a20b003ac7723570f5840841f9`. All original
source, helper, runtime and unchanged canonical-runner pins are retained in
`source-origins.json` and `reconstruct.py`.

| Row | Original mode/base/index | Encoded actions | Cutoff exponent |
|---|---|---:|---:|
| 703 | ordinary / 18013 / 564 | 790 | 53 |
| 704 | ordinary / 9649 / 240 | 789 | 48 |
| 705 | ordinary / 21881 / 728 | 793 | 42 |

All three retain search exponent 53 and the full original initial depth 55.
The Lean generator is byte-identical to the accepted template. The emitter
changes only the descriptive heading and exact allowed row set. Every full
pending frontier, optional state, ratio and remaining code is serialized.
Segments consume 16 actions, except the measured positive final segment; implicit
zero-code actions continue until the actual cursor is `([], 0)`. The 4096-action
cap only rejects generation that has not terminated. Actual action counts and
generated proof results remain unobserved at this static checkpoint.

The controller adds required `--outer-seconds` with a finite positive limit at
most 7200 seconds. Its deadline starts at module entry, covers all reconstruction
stages, and supplies only the remaining time to canonical polling. The outer
workflow controller independently enforces the complete child wall deadline.
A final deadline guard also runs immediately before accepting the reconstruction.
Every timeout fails and preserves available evidence. Individual generation and
canonical proof commands retain the exact 300-second and 3500-MiB caps; the
unchanged canonical verifier still compiles a fresh source-only snapshot,
replays every module, and checks the literal contracts and complete named axiom
inventory.

`control-validation.json` records actual successful Python AST parsing,
source/contract/parent pin checks, exact action decoding, template substitution
and deterministic positive/expired deadline-guard checks. The executed script,
exact command and combined native output are retained in `validate_controls.py`
and `control-validation-command.json`. The full delta against the accepted
679/681 controls is `generation-control.delta.diff`.

The first static-check revision predates only the final acceptance-time budget
guard and is preserved under `revision-001-before-acceptance-guard/`.

These checks did not invoke Lean, generate a trace, install a runtime or mutate
any Git ref. Hosted source generation, strict compilation, native replay and
independent actual-evidence review are still required before a finite-row proof
verdict. No whole-H3, stock, upstream or leaderboard acceptance is asserted.
