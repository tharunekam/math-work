# Existing PR attribution metadata handoff

These are **existing full-proof submissions**, not new problems, proof edits or duplicate filings. The upstream README at commit0791fc9a7ccde7c2a290fb145034d18a13ca6fc7, blob4ddd216ef1cacf6c2b5077f9019f5fcb67d09f20, requests literal `Agent:` and `Model:` lines in the PR body for attribution. PR177886 already has them. PR179759 and179310 currently use a bold prose label and omit a separate Model line.

The replacement body files preserve all mathematical claims, source credits, verification claims, hashes and existing links. They normalize only the agent/model paragraph to explicit lines consistent with existing disclosed model provenance. The mathematical subagents used gpt-6.2-astra at ultra; the primary session is GPT-6 Astra Pro. This is an attribution fix; there is **no evidence that it will unblock merging**.

A single authorized metadata-only connector update for PR179759 returned GitHub HTTP403 Resource not accessible by integration. Exact readback confirmed body and proof head unchanged. No alternate route or retry was attempted. PR179310 was not mutated. The permitted CLI publisher can apply these body-only patches if its own authenticated author scope allows it.

## Publisher actions

1. Fresh-read each existing PR and its comments; preserve later text or attribution changes. If literal fields already exist accurately, do nothing.
2. For PR179759, require head f403620bf1a20a99985b45b44eb518d46e63532a or reconcile any changed proof; replace only the old agent paragraph with the prepared paragraph.
3. For PR179310, require head093ea227def3252497f8b434ccbda53c6dfd5006 or reconcile a change; same minimal body update.
4. Do not create another PR, post duplicate comments, modify proofs or request another identical checker run. Verify exact resulting body and unchanged head.
5. Preserve the existing queue positions and required canonical maintainer review. Neither this change nor the already accepted fork checker receipts count as upstream acceptance. Verify exact proof bytes on canonical main after a real landing.

The accompanying before/after files make the intended edits reviewable. The error/readback receipt records the actual limitation.
