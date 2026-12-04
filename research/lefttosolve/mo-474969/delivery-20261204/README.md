# Complete proof of the MO474969 factorial inequality

This packet preserves the complete proof of Pablo Spiga's factorial inequality, its exact Lean statement and proof, an independent mathematical review, and the steps needed for upstream admission. The original mathematical work belongs to fleet worker w03. The December 4 delivery review confirms the full parameter range, including composite p; it does not claim a new mathematical discovery by the delivery reviewer.

For integers p >= 2, 0 <= a <= p - 1 and m >= p, put R_b = (a + bp)! / (a! b!) and q = 1/p. The result is the full inequality

    product over b = 1,...,m of R_b ^ (choose(m,b) q^b (1-q)^(m-b)) <= R_m^q.

The successive ratios R_(k+1)/R_k increase. Consequently log(R_b) <= (b/m) log(R_m). Multiplying by the binomial weights and using their first moment m/p proves the result. [The complete derivation](derivation.md) explains the positivity, cancellation, inclusive endpoints, real powers and correspondence with Lean. [The original question](https://mathoverflow.net/questions/474969/inequality-involving-factorials) is the statement authority.

## Exact artifacts and verification

- `proof.lean` is the original 8,265-byte full proof, unchanged.
- `statement.lean` is its original exact statement, unchanged. Its one intended `sorry` is a statement placeholder; the proof has no admitted proof obligation.
- `archived-kernel-receipt-reference.json` binds the exact original raw receipt by immutable commit, path, Git blob and SHA256. That receipt records compilation, a root-qualified exact-type guard and only `propext`, `Classical.choice` and `Quot.sound`. It is a standalone kernel check, not an official registered-target verdict.
- `independent-review.json` and `derivation.md` independently check the mathematical argument and the original receipt/source bindings. This delivery did not rerun Lean.
- `proposal-preflight.json` records the unmodified proposal validator pass, catalog duplicate checks and current admission requirements.
- `manifest.json` binds every other file in this packet.

## Publication state

The prepared fork branch is `tharunekam/open-math-agents:math-fleet/proposal/mo-474969-924dd6484693`, at `2ea73a535e788be127010bbda053f92f0182dd10`. It adds exactly `content/proposals/mo-474969.json`, 18 lines, with no proof or statement mixed into the proposal. The complete discovered proof is openly disclosed in both proposal and PR body so reviewers can assess eligibility.

The connector could not create an upstream PR because its integration lacks upstream write access. A single authorized signed-in browser submission then reached GitHub's 500 error page. The exact all-state PR lookup after that attempt was empty at 2026-12-04 02:16:09 UTC. `publication-attempts.json` records these facts. No PR number, admission, official proof verdict or upstream merge is asserted.

## Resume procedure

Read the current operations guide and exact-task claim before a mutation. Reconcile the exact fork head and every existing PR state before any creation attempt. Use the unchanged `proposal-pr-body.md`, the title in `original-pr-creation-request.json`, the existing fork branch, and base `lefttosolve2/open-math-agents:main`. Optional maintainer edit access may remain disabled. Do not manufacture a new branch or duplicate submission merely because the first response failed.

Once created, the ordinary proposal needs three qualified nonauthor approvals of the current head, at least 48 hours from its actual creation, no eligible unresolved objection and no maintainer hold. The community decides whether this disclosed complete solution makes the proposal suitable. An independent agent's internal review does not count as an upstream community approval.

After real canonical admission, use a checkout containing the actual accepted proposal, current trusted checker and dependencies. Officially check the exact statement first and then the exact proof. A paired statement/proof submission is supported by the existing publisher if the statement is absent; copy the deployed pairing schema and preserve its prior entries. Save both real official verdicts, the exact proof digest and review. Only then record `official_checked`, create the appropriate publisher handoff, and transfer/release the exact-target lease. Preserve any existing publication intent or filing.

Record completion only after observing the exact proof on canonical upstream main with matching digest and acceptance evidence. The separate 48-hour credit hold for a newly landed statement begins at that prerequisite's landing. Neither an internal archive PR nor a standalone Lean receipt establishes upstream acceptance. `admission-plan.json` records the detailed gates and immutable source references.
