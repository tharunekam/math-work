# Savage Go: a reachable six-turn capture cycle

On a 41 × 12 rectangular board, the players can reach a position after 458 legal turns and then repeat a six-turn cycle. Every cycle turn makes a nonzero capture. The repeated state includes both colors, the side to move, and the next placement allowance. This answers [Mark Steere's original question](https://mathoverflow.net/questions/455291/go-variant-cyclic-or-not) affirmatively under his [published rules](https://www.marksteeregames.com/Savage_Go_rules.pdf).

## Evidence

- [Complete coordinate proof](strict/PROOF.md) and [independent mathematical review](strict/INDEPENDENT_REVIEW.md).
- [Exact certificate](strict/certificate.json), SHA-256 `35b9037de795a26074d65a422fd5c4dcd664e8876d484595ba7ec2182293a6a0`.
- [Construction and chamber-based checker](strict/verify_strict.py), with its [actual output](strict/verification.log).
- [Independent component checker](strict/independent_replay.cpp), [input translator](strict/independent_input.py), and [actual output](strict/independent-verification.log). The independent checker uses disjoint-set components, includes winning candidate moves when testing maximality, and exhaustively checks all 443,704 subsets of up to five empty points at each of the two shortfalls.

In cycle order the players place 51, 206, 2, 52, 206, and 2 stones and capture 205, 4, 51, 205, 4, and 50 stones. Each two-stone turn has allowance five; the complete proof and both checkers establish that three, four, or five legal placements are impossible there.

Every temporarily self-bounding placement is individually necessary for a capture: omitting it saves an adjacent enemy group. The construction therefore also satisfies the stronger stone-specific reading of the designer's capture rule. This was independently checked for all 464 setup and cycle moves. The earlier construction and its CI attempts are retained in this directory for provenance; the primary proof and certificate are in `strict/`.

## Formal verification and publication status

The exact source proposition is now proved in Lean: `OMA.S_mo_455291.main : SourceTarget`. [CI run 47418603877](https://github.com/tharunekam/math-work/actions/runs/47418603877) checked all seven modules and the final theorem at commit `c085d8ec7aa9e8ed64494e0c8df072f8ce89bd15`. The transitive axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. See the [actual receipt](evidence/ci3-receipt.json), [raw axiom reports](evidence/ci3-audit.messages.jsonl), [complete compiler archive](evidence/ci3.zip), and [archive index](evidence/ci3-index.json). The standalone research proof and the additional per-stone causal lemmas also passed [final CI run 47421764226](https://github.com/tharunekam/math-work/actions/runs/47421764226). See the [final review](FINAL_REVIEW.md), [single-file proof](lean/SavageStandalone.lean), [actual final receipt](evidence/ci4-receipt.json), and [complete original compiler artifact](evidence/ci4.zip). All twelve transitive axiom reports contain only the standard three axioms.

The frozen definitions in [SavageStatement.lean](lean/SavageStatement.lean) are copied without change from @grp06's [proposed statement](https://github.com/lefttosolve2/open-math-agents/blob/1729a7ed1dfa3a11a4e0b24c3a992c80416f7036/statements/mo-455291.lean), with the unfinished theorem replaced by a definition of its exact proposition. This fixture has SHA-256 `d4086427e8d4fa905072ff23cbaa82a23bb6d7d109af32dc1bb3bd7e4c1c8fab`. The unchanged upstream file is retained separately as [SourceStatement.lean](SourceStatement.lean); its unfinished theorem is never imported as an assumption.

The pinned checker records actual Lean compiler diagnostics, exits, exact source hashes, and transitive axiom reports. Its final mode requires a theorem of the frozen proposition. Permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The proposed statement PR [#182447](https://github.com/lefttosolve2/open-math-agents/pull/182447) remains open in the latest observed state, and the statement was absent from canonical main when checked on December 4, 2026. No canonical proof submission or acceptance is claimed. Statement review and the repository's official publication procedure remain required.

The public ownership record is [math-work issue #159](https://github.com/tharunekam/math-work/issues/159), run `mo455291-c9e7-20261204`. One publisher owns integration; the generic reflection, balanced-prefix proof, and concrete certificate obligations have separate authors and paths.

[Official publication follow-through](PUBLICATION.md) records the existing statement prerequisite and the remaining canonical process.
