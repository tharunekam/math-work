# A275656: independent narrow adapter review

**Verdict: PASS.** Each proposed variant adds exactly one A275656 target-map entry to the frozen A267861 version. Removing that single line reproduces the corresponding baseline byte-for-byte. No other code, diagnostic text or workflow byte changed. No runtime or helper execution was performed.

| Variant | Bytes | Proposed SHA-256 | Baseline SHA-256 |
| --- | ---: | --- | --- |
| `verify_request.py` | 6355 | `ce59299ecead9722250b36a955d206bb147f9c8470ec1223471cf95b693a40c4` | `776a479bf58b235f2a89d1c0c6e057d0fa473b6875bfd05456f881f79b01b45b` |
| `verify_artifact.py` | 17341 | `2dd13f1940aeb458a440b1dec27c7c4dd2106e8991e574a86ce56578328121f7` | `0120e8ee30b04b57803fc8b879f28c494fa98be113ca7456e4a94ba85ca3f090` |
| `verify_pr_artifact.py` | 11481 | `ce1a96f5f4bbbf8c76f25d977871c3523a3042d79234b08cda5075a378c3e6eb` | `79679970e2244398902322997222816e3df13a278cf740743b5e128a630f72ff` |

Static AST inspection confirms that all three existing target mappings are preserved and only the fourth entry is added. The full generated diff equals `EXACT_DELTA.patch`, SHA-256 `6a92e4e55847de8b7b227913f6435ab22f4b798ffcaff637e17bb5c6f2a97ad7`.

## Exact new mapping

The new target is `oeis-a275656.R1.H1`. Across the three map layouts, the entries consistently identify:

- Reduction: `reductions/oeis-a275656.R1.lean`.
- Reduction Git blob: `09b71544e25514078575e140b5f17aac66acd2fd`.
- Guard type: `OMA.R_oeis_a275656_R1.H1`.
- Import: `OMAReductions.R_oeis_a275656_R1`.

The locally recomputed reduction blob and SHA-256 `aa728e0cac2aa08c9b96611a0c7d547af5e23df3eb12f0a6f02d8582508381c1` match the literal source already independently reviewed. The local controller-authenticated admission records the same blob at main `0359fcdc807047ee0eda3b5c83418506e3ac8874` and the frozen official-checker commit.

## Preserved checks

Exact byte reversal establishes preservation of the fixed repository and path constraints, source S versus workflow W provenance, canonical proof and request identities, mapped prerequisite check, frozen verifier/checker and dependency pins, actual compiler/checker success gates, root-qualified guard, exact compiled source and permitted transitive-axiom checks.

It also preserves both earlier auditor repairs: parsing the already hashed archive bytes and claiming a fresh output directory atomically. The PR auditor retains its first-attempt restriction, authenticated checkout-log M binding, `(B,S)` commit-parent relation, actual compile/final acceptance gates, exact artifact digest and `verdict.problem` checks.

The reused workflow remains exactly 7316 bytes, SHA-256 `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`. Read-only contents permission, disabled persisted checkout credentials, shared `math-fleet-verify` concurrency, `cancel-in-progress: false`, queue policy and runtime/cache configuration are unchanged. No new workflow is introduced.

## Scope

This approval covers only the static target-map extension. The new immutable proof source S and request/W binding, actual hosted acceptance and later PR acceptance remain separate evidence. No source/baseline edit, remote read or write, CONTROL change, synthetic evidence or runtime result occurred in this review.

The full identities and checks are recorded in `ADAPTER_REVIEW.json`. The reviewed proposal metadata has SHA-256 `80543f2e36220a7147ca994161769eb94906731df36595760047d2bbd9e2dd50`; the prior A267861 review has SHA-256 `066ed6233b5e634c595f1c2d86bb965cd9f0e70a9a2cb2e2bc0a77f595971f02`.
