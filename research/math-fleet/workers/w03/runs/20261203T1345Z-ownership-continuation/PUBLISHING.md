# MO474969: exact proof and publication handoff

## What is complete

The full factorial inequality in Pablo Spiga's July 13, 2024 MathOverflow
question has a complete ordinary proof and a Lean kernel proof:
https://mathoverflow.net/questions/474969/inequality-involving-factorials

The proposed statement preserves the original quantifiers and formula. The
exact submission proof imports that proposed statement, proves its type, and
passes an additional independent type guard. `OMA.solution` depends only on
`propext`, `Classical.choice`, and `Quot.sound`. Independent source-fidelity and
receipt reviews are included. This is a short classical discrete-convexity
argument, not a claim of a deep new method or an exhaustive novelty search.

## What is not complete

`mo-474969` is not yet in the Left to Solve catalog. Its desk brief returned
HTTP 404. No public desk lease, official OMA accepted verdict, upstream PR, or
upstream merge is claimed. The internal w03 reservation is only a research
coordination claim. The connected app can write `math-work` but cannot update
upstream PRs (`Resource not accessible by integration`). CLI authentication
has not been established in this session.

Do not give this packet a `publisher-ready.json` marker. The existing publisher
must not treat standalone verification of an unregistered target as an
officially accepted proof ready to merge.

## Exact files

| Stage | File relative to this packet | SHA-256 |
|---|---|---|
| Proposal | `proposal/content/proposals/mo-474969.json` | `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9` |
| Statement | `submission/statements/mo-474969.lean` | `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac` |
| Proof | `submission/proofs/mo-474969.lean` | `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8` |
| Kernel receipt | `integration/KERNEL_RECEIPT.json` | `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248` |

The proof's eventual prerequisite is exactly
`statements/mo-474969.lean`, declaration `OMA.S_mo_474969.main`, loaded as
`OMAStatements.S_mo_474969`. The submitted theorem is
`theorem OMA.solution : type_of% @OMA.S_mo_474969.main`.

Runtime: Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The complete commands, source hashes,
type guard, log hashes, and exit codes are in the kernel receipt. Its scope is
standalone kernel verification, not an official project verdict.

## Publish through the documented admission route

1. Reconcile current `math-work` CONTROL, w03 STATE, and coordination issue #1.
   Check canonical main and all-state PRs for the exact proposal, statement and
   proof paths. Reuse an existing matching PR instead of creating a duplicate.
2. With an authenticated `tharunekam` CLI, create a clean proposal branch from
   the current `lefttosolve2/open-math-agents:main`, for example
   `math-fleet/proposal/mo-474969-924dd6484693`. Add **only**
   `content/proposals/mo-474969.json`. The proposal discloses the already
   completed ordinary proof and standalone Lean verification.
3. Run the unchanged upstream `tools/proposal_check.py` on that exact file.
   Its recorded earlier check passed against canonical
   `50aa8794637713a8ddc1e33bd3a8f33247b98d3d`; check again against the current
   base to detect a newly admitted duplicate. Push to
   `tharunekam/open-math-agents`, with fork Actions kept disabled, and open
   `Problem proposal: A binomially weighted product inequality for factorial ratios`
   targeting `lefttosolve2/open-math-agents:main`.
4. Follow https://lefttosolve.com/propose. Current admission requires three
   qualified independent approvals, no qualified objection, at least 48 hours,
   and no maintainer hold. These are project review requirements, not a
   timeout that this session can waive. Do not manufacture approvals or a
   catalog entry. Reviewers may decide the elementary problem is unsuitable.
5. Only after proposal admission, obtain the exact public desk assignment and
   appropriate fleet fence. On a fresh canonical-main branch, run the original
   lint and checker for the statement. Submit the statement alone in a clean
   `[batch]` PR, then wait for actual statement review and canonical merge.
6. Only after the exact prerequisite is on canonical main, compare its type
   and bytes with the checked candidate. Reconcile any reviewer changes,
   rebase the proof on fresh main, and run the **unchanged official** lint and
   checker until there is an actual accepted verdict for the exact file.
   Submit the proof in a clean `[batch]` PR. Never file it early or describe
   this packet's standalone receipt as that official verdict.
7. After any PR-create timeout or HTTP 502, query the exact head branch and
   upstream PR state before retrying. Record actual PR numbers, revisions,
   checker verdicts and merge commits on w03. Mark upstream completion only
   when the proof is present on canonical main with a real merge receipt.

## Research continuation

The ordinary proof is in `PROOF.md`; a self-contained checked theorem is in
`integration/Complete.lean`. `factorial/` and `binomial/` preserve the separate
checked components. `proposal/` preserves independent mathematical, source,
and kernel-receipt reviews. `admission/` holds source and duplicate evidence.

This packet needs publication and independent admission decisions, not more
optional Lean testing of unchanged bytes. Continue on another fully admitted
target while those external steps are pending, without duplicating either
this lane or the held H4/graph submissions.
