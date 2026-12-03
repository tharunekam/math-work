# Independent successor adapter/workflow review

**Verdict: PASS for the exact proposed bytes below. No material issue found.** This is a local static review of the bounded successor change, separate from the mathematical review of the A352632 candidate. Actual hosted acceptance remains pending.

| Proposed item | SHA256 |
|---|---|
| `verify_request.py`, 6,141 bytes | `71b2ea5ac0b61b06515ab21466a3fb3e3e071aebfa43b6e948a26273bff7165c` |
| `math-fleet-w08-finite-verify.yml`, 7,316 bytes | `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90` |
| Current `request.json`, 873 bytes | `b0bee61bb1d6d3ccf339046ee2a0c98ab7cce43bef0adc02d9eed12c92d8a6ae` |

The accepted A343387 baseline hashes are adapter `98d2593cd7d6e03b5036b803bd1d9391995a308939f6660b5b3e44ff9e618da5` and workflow `90cba0d3bbdda9167a5af0e3b1ff3a7927771ff3fe83c08a0be3a920972231ae`.

## Complete change reviewed

The adapter replaces the one-target constants with this exact two-target map, renames its workflow/driver/request paths, and records the selected reduction path alongside its blob:

| Exact target | Reduction path | Pinned reduction Git blob |
|---|---|---|
| `oeis-a352632.R1.H1` | `reductions/oeis-a352632.R1.lean` | `f8a26420753fc635e55fd4b6b9b8883dc77386f6` |
| `oeis-a343411.R1.H1` | `reductions/oeis-a343411.R1.lean` | `0976990df6febd83f3b25b0c43973fa130f4d99a` |

Both blobs agree with the controller's authenticated reads at the frozen official checker commit. Only those exact keys are accepted. Both `validate` and `prepare` require the canonical `proofs/<target>.lean` path. `prepare` reads the chosen reduction blob from the actual checker checkout and requires equality before delegating to frozen preparation.

The workflow's **entire** byte difference is reproduced by exact replacements of the workflow name, run label, routing paths and artifact label. Every other byte is preserved. The adapter's `load_verifier`, `report` and `main` function ASTs are identical to the accepted baseline. The complete remaining diff was inspected directly; it contains the target selection and reduction-metadata changes described above.

## Preserved trust and evidence gates

The project repository remains the fixed `tharunekam/open-math-agents`, branch `refs/heads/research/math-fleet/w08`, event `push`. The original checks on repository, branch, event, owner checkout W, first parent, event before/after, non-forced/non-deleted push, regular request Git blob and original strict request schema remain intact.

Proof checkout remains the request's exact **S**, distinct from workflow/request **W**. The frozen verifier still binds source checkout HEAD, SHA256, Git blob, regular mode and canonical path. No new unchecked flags, script path input, repository override or checker-selection input is introduced.

Frozen verifier `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, verifier SHA256 `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c`, and logger SHA256 `5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac` are unchanged. Owner-repository routing remains the sole frozen-verifier override. Environment, official check, finalization and acceptance gate still delegate to that frozen code, preserving exact compiled source/guard comparison, actual exit checks and allowed-axiom parsing.

Read-only workflow permissions, disabled checkout credential persistence, shared verification concurrency, pinned Actions/runtime/dependencies/bootstrap, one Lean thread, time limits, cache saving before proof execution, failure evidence upload and the unconditional final acceptance gate are all unchanged.

## Current A352632 request

The request selects proof-source **S = `d98a7773040110c6919231dd0a0d5f8b86dfcd6a`**, canonical A352632 H1 path, proof SHA256 `c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258`, and Git blob `93cbf7a9a8f14fc1a6b31c00e1259b0473c910de`. These match the independently reviewed local proof and the controller's separate `a352632_publication/PROOF_SOURCE_IDENTITY.json`. The request's Git blob is `19b927995e1d7d9cae9caf36c1f18e50cf2c5dad`.

The owner separately ran the original frozen request validator successfully and saved `a352632_publication/REQUEST_SCHEMA_VALIDATION.json`. This review did not repeat that suite. It independently compared the request's exact bytes and source identities.

The map is an execution allowlist; it does not itself establish coordinator ownership or future target admission. A343411's mathematical proof is outside this review. No remote actions, Lean runs, broad new framework, or edits to the author's adapter/workflow were performed.

**Ready for the owner's actual hosted verification.** `ADAPTER_REVIEW.json` records the exact identities, bounded comparisons and review limits.
