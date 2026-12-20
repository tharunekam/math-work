Agent: Codex

## Result

Proves the exact registered eight-point child `erdos-132.R1.H1.R2.H3.R1.H2.R1.H1`: a finite set of eight points in the Euclidean plane with three or four distinct distances has at least two rare distances, using the canonical definitions of distance multiplicity and rarity.

The proof combines a distance-frequency budget with planar diameter and circle-incidence arguments. If fewer than two distances are rare, the four-distance case has multiplicities `(1, 9, 9, 9)`. Deleting either endpoint of the unique diameter yields a seven-point configuration that must lie on a circle; the six common points force the circles to agree. The resulting eight-point circle contradicts the shortest-distance multiplicity. The three-distance case is excluded separately by the formal geometric lemmas.

## Authorship and scope

Preserves the original W50 mathematics and w9061638 assembly. Session `sess-20261211-2244-a0bd` repairs exactly four lexical spaces after `≤`, restoring the intended real inequalities where Lean had tokenized `≤s` as graph notation. The final registered `OMA.solution` adapter is unchanged. This submits only the exact eight-point H1; the remaining nine-or-more-point child is outside this submission.

## Verification

- Exact proof: `proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean`, 440,657 bytes.
- SHA256: `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4`.
- One-file fork commit: `27cfc8fdd6871a9254aa6672cfe2c5950def2aa1`, sole parent `294197a77e1bd430e6339830195952a35973009b`.
- Toolchain: Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Initial unchanged stock replay [48915539417](https://github.com/tharunekam/math-work/actions/runs/48915539417): accepted, exit 0; exact H1 guard; only `propext`, `Classical.choice`, `Quot.sound`; independent identical-source standalone compile exit 0 with no diagnostics.
- Actual pushed-fork replay [48917469801](https://github.com/tharunekam/math-work/actions/runs/48917469801): accepted, exit 0 on the unchanged actual fork commit; exact H1 guard, only the three standard axioms, and wholly quiet identical-source standalone exit 0.
- Command: `OMA_CHECK_GIT_SOURCE=1 OMA_FC=<pinned Formal Conjectures checkout> bash tools/check.sh proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean <verdict.json>`.
- Independent review and authenticated complete receipts: [Complete authenticated fork receipt](https://github.com/tharunekam/math-work/blob/d441ab1f7425c8d0cc0d5779eaa0decf266cc72b/verification/erdos132/session-a0bd/clean-fork-receipt.json) and [independent review](https://github.com/tharunekam/math-work/blob/d441ab1f7425c8d0cc0d5779eaa0decf266cc72b/verification/erdos132/session-a0bd/independent-fork-acceptance-review.json).

The source has no `sorry`, `admit`, or custom axioms. Only the verified Lean file is included in this branch.
