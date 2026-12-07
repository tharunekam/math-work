# Final mathematical and kernel review

## Result

The construction answers [Mark Steere's original question](https://mathoverflow.net/questions/455291/go-variant-cyclic-or-not) affirmatively. A legal path of 458 turns from the empty 41 × 12 board reaches a six-turn cycle. Every cycle turn captures enemy stones, no turn eliminates the opposing color, and the complete position, player, and allowance repeat.

The [primary coordinate proof](strict/PROOF.md), [independent source review](strict/INDEPENDENT_REVIEW.md), and [exact certificate](strict/certificate.json) describe the stronger construction. Its certificate SHA-256 is `35b9037de795a26074d65a422fd5c4dcd664e8876d484595ba7ec2182293a6a0`. Every temporarily self-bounding new stone is individually necessary for an enemy capture.

The independent replay uses a separate disjoint-set implementation. It checks all 464 setup and cycle moves, verifies the per-stone counterfactuals, and enumerates every one of the 443,704 candidate subsets at each compulsory shortfall. The [raw replay output](strict/independent-verification.log) records the actual run. The proof also gives the structural maximality argument: surviving groups with six liberties exclude all but the two legal placement points.

## Exact source proposition

The definitions are those proposed by @grp06 in [upstream PR182447](https://github.com/lefttosolve2/open-math-agents/pull/182447). The original source fixture has SHA-256 `027787d50423536108e11c6824bf0f0cc8b477ab15e4d072cea7336432b96349`. The frozen [SavageStatement.lean](lean/SavageStatement.lean) preserves those definitions byte-for-byte and changes only the unfinished theorem into a named proposition, `SourceTarget`. Its SHA-256 is `d4086427e8d4fa905072ff23cbaa82a23bb6d7d109af32dc1bb3bd7e4c1c8fab`.

The target requires a reachable position, a legal nonempty-capture edge, and a return path after that edge. Its placement rule compares with all legal alternatives, including winning alternatives. Its state includes the move allowance. The proof does not import or use the unfinished theorem in the original fixture.

## Actual final Lean check

[CI run 47421764226](https://github.com/tharunekam/math-work/actions/runs/47421764226), job `145351934480`, checked commit `5d4e654e49368991e2e41a707507d98585cc6d58`.

All eight proof modules, the single-file research proof, and both generated audits exited zero with no errors. The twelve transitive axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The compiler's remaining messages are style warnings.

The [296,687-byte standalone research proof](lean/SavageStandalone.lean) imports Mathlib only and proves `main : OMA.S_mo_455291.SourceTarget`. Its SHA-256 is `cc8f74826180a99893fa3f5f0c79093cdf36030c0994ba5d505b814c899c69d1`. It is generated from the exact checked module bytes, with separate sections preserving their local contexts. The checker regenerates and compares that file before compiling it independently.

The auxiliary theorems `seed_essential`, `entry_essential`, and `strict_cycle_essential` also passed, both in the modular build and the standalone build. They formally establish the additional per-stone capture-necessity condition.

The run pins Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Proof compilation runs with networking disabled and read-only source mounts. The artifact binds the source certificate, module hashes, generated audit text and line locations, actual compiler messages, exit codes, and dependency pins.

The [complete original artifact](evidence/ci4.zip) has SHA-256 `ad8ecb4bdfb128e6e97cdaec89635ffbc4148028677e4f3307f5320574df51e7`. Its [index](evidence/ci4-index.json) lists all 59 members. The [actual final receipt](evidence/ci4-receipt.json) has SHA-256 `9305b5fd21bc89e2797096a1b75184bb1fd674d95079970add14ca8d687c73db`. Re-running the exact receipt checker on the downloaded raw artifact regenerated that receipt byte-for-byte.

## Publication boundary

The mathematical answer and frozen source proposition are complete and checked. This research verification is separate from the repository's official submission checker and canonical acceptance. The receipt records that distinction explicitly.

The pending statement remains credited to @grp06; this work does not create a competing statement claim. Official import-compatible proof packaging must reuse that statement's actual constants and follow the normal publication process. [Publication status](PUBLICATION.md) tracks that next step.
