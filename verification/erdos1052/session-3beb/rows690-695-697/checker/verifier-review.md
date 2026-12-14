# Native verifier and finalized request review

**PASS_VERIFIER_REQUEST_AND_ACTIVATION_PIN_REVIEW.** Reviewer /root/swarm_audit, session sess-20261214-0600-3beb. No blocking defect was found. Actual native row acceptance remains pending.

The reviewed checker has SHA256 `c5af7cdaa9dff970ccf0726199d2fc2e5bccd4d4334030ce33fa8c8c53a18330` and 31,988 bytes. Its accepted baseline is `121c9281536142c976b8a83e88fb2d5f170d77fbccbf276a4c07e0f5279bed15`. All 21 unchanged helper/method ASTs match, including hashing, imports, watchdogs, strict compilation, replay, object sealing and export. The main entry point only adds required --audit-sha256. Execute binds the new exact rows and derives complete counts from the authenticated audit.

The three actual audit rows pass metadata preflight. Twenty independent malformed variants reject, covering row identity, original pins, exact signatures, counts, missing/duplicate/foreign/traversal paths and invalid guard bindings. These were pure in-memory metadata checks, with no Lean process launched.

| Row | Segments | Compiles | Replays | Commands | Bound inputs |
|---:|---:|---:|---:|---:|---:|
| 690 | 24 | 31 | 31 | 63 | 33 |
| 695 | 24 | 31 | 31 | 63 | 33 |
| 697 | 25 | 32 | 32 | 65 | 34 |

## Exact pin chain

- Source commit `3facff8f70077d3a5ac541b9c8a365f66420e609`: all 82 committed proof-module blobs/sizes match local frozen sources. Full API reads of the audit, three originals, three foundations and three guards reproduce the reviewed identities.
- Construction audit `7b0cd112041d83f7406dc10a59d866a2b66af54cc03c4c9e8e93688e88b2b23e`: the request exports this value through workflow pins.audit_sha256 into required --audit-sha256, authenticating the exact audit before use.
- Prepared request `f04218e0a1527da0318b8d4504ee691b0a24dc242987acd8080e3b8bf90dcdc3`: source, verifier, audit, runtime, limits, axioms and counts agree.
- Activation commit `aa7eb6737869d3fc63b16cf595f642dab8bdf9c4`: complete API reads confirm active request.json, checker and workflow are byte-identical to the reviewed prepared files.

The unchanged native gates require exact originals, fresh numeric/Init replay, every importing module and literal guard, standard-only axioms, bounded strict compilation and stable source/object/SDK identities. No retry or partial-result acceptance was introduced.

The report field original_contract.historical_claim_commit now stores original source revision 61fa3e91347285df3e135ed9ecc204f34b9a0f56; it does not name the new ownership claim. This metadata naming detail does not change source binding or proof acceptance. Upstream and Mathlib revisions remain context; no stock/upstream acceptance is claimed by this finite gate.
