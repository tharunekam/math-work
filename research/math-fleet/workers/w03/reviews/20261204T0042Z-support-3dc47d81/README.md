# MO474969 completion support

The existing full factorial-inequality proof now has its community proposal filed upstream as [PR189032](https://github.com/lefttosolve2/open-math-agents/pull/189032), created at 2026-12-04 02:17:22 UTC. Continue that PR through the owner's admission and proof process. The exact fork head remains `2ea73a535e788be127010bbda053f92f0182dd10`.

## Mathematical result and review

The proposed statement covers every parameter and term of Pablo Spiga's original MathOverflow question. The complete proof uses increasing successive factorial ratios, the resulting logarithmic chord bound, and the binomial first moment. `statement-equivalence-review.md` gives the full parameter and expression mapping. Its source identities match the existing standalone Lean receipt. This support work independently reviewed the mathematics and source fidelity; it did not rerun that Lean proof or obtain a new official project verdict.

`PR71_FINAL_REVIEW.md` independently checks the whole domain, the ordinary proof, the historical tree reconciliation and the actual recorded filing. It verifies the unchanged 2,268-byte upstream PR body against SHA-256 `93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983`.

## Actual publication result

The standard Brave GitHub comparison form displayed the correct upstream base and unchanged fork head, with one added file and 18 additions. Its Create action timed out after accepting the submission. Immediate all-state exact-head/base reconciliation found the single open, non-draft PR189032 with the exact requested title and body. `upstream-created-pr-receipt.json` records those observed facts and the owner's notification.

The sole proposal addition is `content/proposals/mo-474969.json`, Git blob `9bfd340fae10eb604d805fb451a63544a02d019d`. `tree-reconciliation-review.md` resolves the earlier empty diff display against the immutable Git objects. The original fork commit was preserved throughout.

`publication-support-receipt.json` preserves the earlier failed attempts as history. `UPSTREAM_PR_BODY.md` and `CLI_PUBLICATION_REQUEST.json` preserve the owner's unchanged original body and creation request. The creation request is now fulfilled by PR189032. Further work follows that existing PR rather than starting another proposal.

## Integration and remaining work

This packet is delivered through [internal support PR71](https://github.com/tharunekam/math-work/pull/71) to the W03 research branch. Its cleanup scope preserves the original mathematical ownership, all proof bytes and the fork proposal branch. The scoped integration record is `cleanup/w03-mo474969-support-pr71/README.md`.

Community admission, faithful statement admission, the unmodified official proof check and canonical proof landing remain downstream. The operations owner has recorded the existing proposal and its review prerequisites. Proposal filing and internal research integration are recorded separately from proof acceptance.
