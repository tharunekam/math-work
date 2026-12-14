# Independent final Group0 gate review

**224 checks passed, zero failed.** This is a read-only review of the final
request, checker driver, and workflow. No canonical checker, Lean process,
kernel process, workflow activation, or remote mutation was performed by this
review.

The gate binds peer Root source commit `ae6d33ac2615c421cf86405e6ba7f2945247c779` and latest
observed upstream `b91f71606d8d9939e7af985a31ccbe36a5a54818`. The separate Root source review
passed 323 checks and all six actual current linter stages.

## Frozen artifacts reviewed

| Artifact | SHA256 |
| --- | --- |
| check.py | `96b36bd55fd15e7e69f80b8d179c83a7362345a6c5fe49186549ddb7081c2f99` |
| request.json | `80dffce6dd3b3cc6dabf0a21cc3f8b0b2711c4d8f82524c059ac3f32a2d768d2` |
| e107-packet-group0-df99.yml | `5d36b0fbe4eec62bda95c49e8908e2fccd3306abbabb501f10df6c2fa3c33c81` |

## Exact changes from the earlier reviewed gate

The driver differs only by changing one module-docstring word from “original”
to “genuine”. Its entire executable AST, all 17 helper functions, and complete
main function are unchanged. The request changes only the peer Root source
identity, source commit and separate ownership attribution, explanatory scope,
and the refreshed immutable upstream commit. The Root theorem/import/target,
four hypothesis contracts, all five other stock stages, four native validation
sources, and all type/axiom audits remain exact matches. The workflow changes
only two Root path references and the upstream checkout commit.

All 103 trusted upstream files and all six canonical ancestor files were read
from the final immutable upstream commit and independently authenticated against
the manifest. The complete tools tree and tools/data diff are unchanged from
the prior `9c31fa9` pin. Every one of the 13 trusted inputs used by the earlier
actual linter executions matches the refreshed manifest exactly; the six exact
contract verdicts and all raw stdout/stderr hashes were verified again without
rerunning the linter. All ten candidate/validation sources were independently
read from the immutable shared source commit and matched their pins.

## Preserved acceptance controls

- Six stock stages in order, with hypothesis counts 4, 2, 3, 0, 0, 0.
- Fourteen fresh native compiler/kernel pairs, 16 exact-type examples,
  28 ordered axiom reports, and 34 required raw commands.
- The unchanged 524288-byte source cap and original execution timeouts.
- Strict native compiler flags: single thread, 24000 MB memory cap, synchronous
  elaboration, warnings as errors, disabled implicit/relaxed implicit variables,
  and JSON diagnostics.
- The actual unmodified stock checker must return accepted verdicts for exact
  fields, an `OMA guard: ok` result, one nonce, and the authenticated final
  theorem's standard-only axiom report after that nonce.
- Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. Native
  ordered reports must occur at their exact generated source positions.
- Native objects are fresh. Only the six genuine stock-built canonical ancestor
  objects are copied into the new native prefix; candidate objects are compiled
  again. Every module is replayed by a separate `leanchecker -v` process, with
  exact output and unchanged imported-object identities.
- Hosted checkouts and actual executing driver/request/workflow bytes are bound
  to the run commit. All external actions use the reviewed full commit hashes,
  checkout credentials are not retained, and workflow permissions are read-only.
- The workflow triggers only for the exact shared E107 branch and reviewed
  paths. Its final artifact step runs on success and failure and retains both
  raw results and the actual gate inputs.

The machine-readable result is
`INDEPENDENT_GATE_REVIEW_PASS_CANONICAL_EXECUTION_PENDING`. Full canonical execution remains
necessary before Group0 can be marked proved or submitted.

Replay from the workspace root:

```sh
python3 audit/root-compaction-df99-review/review_gate.py
```
