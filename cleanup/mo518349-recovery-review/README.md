# MO518349: recovered proof and current publication decision

## Status on December 4, 2026 UTC

The independent written derivation from the December 2 session is preserved here, with the exact reviewed Lean source and typed guard. It proves that, for all positive N, D, D₂ and A, the original algebraic relation on Z/NZ is either looped or bipartite. This covers both squarefree and arbitrary moduli, including nonunits.

**The open-problem proposal is retired.** A public proof by `siddsg7`, published December 2, 2026 at 15:34:11 UTC, now settles the same full statement. Its prime-power argument and Chinese remainder step cover both questions. We make no historical-priority claim and will not submit this as a newly open catalogue problem.

- Public proof: https://gist.github.com/siddsg7/a71920d7ae9b024edef0acd4f9273635
- Public proof revision: `df818b25a3a9f6f6b435471a0165ae516a8b1164`
- Original question: https://mathoverflow.net/questions/518349/non-bipartite-graphs-with-edges-u-v-such-that-uvd-w-0-and-wd-2a-0
- Proposal eligibility rule: https://lefttosolve.com/propose

The December 2 proposal-format preflight and reviews are historical records. They do not override this new source finding. The catalogue has no exact entry, and the current lookup found no matching proposal or proof PR in the canonical repository or submission fork. No proposal file was committed in the earlier fork session: its created branch remained at `118589cf2085df53daac7b1e2f7105b2280328d5` when last checked there.

## Verification boundary

`MO518349.lean` and `MO518349Guard.lean` were recovered byte-for-byte from this conversation after the scratch workspace expired. Their SHA-256 digests match the independently reviewed December 2 artifacts. The source guard retains all four positive parameters, all residues, the original existential witness and both equations, and the original whole-relation looplessness condition. Separate AI mathematical and source reviews passed.

**No Lean compiler run or axiom-audit output exists for this draft.** `mo518349-helper-source-review.json` is a lexical, source-binding and statement review, not a kernel receipt. `mo518349-proposal-preflight.json` is a proposal-format receipt, not a proof verdict. There is no official proof acceptance, publisher-ready marker, submitted proof, or upstream credit for this work.

## Recovery scope and next action

This is the exact cleanup task `cleanup:mo518349-recovery-review`, with operations claim `703d8b1c7f726489807a57e1a1da84f042db7910`, generation 1. The checkpoint adds only the disjoint `cleanup/mo518349-recovery-review/` directory on `research/math-fleet/w10`. It changes no existing worker state, lease, request, workflow, or mathematical target. The live w10 owner continues its separate A214294 task.

The recovery task is complete when these exact sources, review records and retirement decision are committed and read back. That completion records archival/review work, not acceptance of a new mathematical solution. Further formalization, if useful for a separately eligible target, must cite the public result and use the current verification and ownership process. The active session will continue with the oldest available registered obligation rather than file a duplicate or obsolete proposal.
