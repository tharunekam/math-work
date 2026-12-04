# Review of the official Savage Go proof against the grp06 proposal

The 228,871-byte proof uses the game definitions in @grp06’s original statement. Its conclusion is the exact proposition of the imported theorem. I compared the text and declaration bodies against the archived research build independently of the assembler. I previously constructed the cycle and contributed its concrete Lean certificates. The official checker also accepted this exact file against the staged prerequisite, with only the standard three axioms. [Proof file](official/proofs/mo-455291.lean) · [Official checker run 47432477745](https://github.com/tharunekam/math-work/actions/runs/47432477745)

## Target and dependencies

The 87-line prerequisite has SHA-256 `027787d50423536108e11c6824bf0f0cc8b477ab15e4d072cea7336432b96349` and Git blob `f8382c297ec269a1a8eaf8dce0065331be2a0cfc`. It is byte-identical to the file staged in official preflight 1. Its text preceding `theorem main` and the complete proposition after that header separately match the definitions and `SourceTarget` proposition in the verified CI4 fixture. [Original proposal at 1729a7e](https://github.com/lefttosolve2/open-math-agents/blob/1729a7ed1dfa3a11a4e0b24c3a992c80416f7036/statements/mo-455291.lean) · [Staged prerequisite](official/evidence/ci1/statements/mo-455291.lean)

The proof’s only import is `OMAStatements.S_mo_455291`. Its only reference to the source theorem is the type expression `type_of% @OMA.S_mo_455291.main` in the header of `theorem OMA.solution`. The body constructs a witness. It never applies the source’s unfinished proof. All references to `Position`, `start`, `captured`, `legalPlacement`, `plays`, `afterMove`, and `step` resolve to the imported namespace. I compared the names of the local declarations with the game declarations and found no redefinitions, target aliases, or duplicate game models. The proposed proof contains no admitted lemma, custom axiom, unsafe declaration, or native decision tactic.

## Comparison with the checked research proof

I extracted the four named sections directly from the official file. On removing the research imports, the outer packaging sections and the numeric options, and normalizing the helper namespace `OMA.S_mo_455291.Cert` to `SavageGoCertificate`, each section was textually equal to its archived CI4 source. The final proof body is the CI4 body of `savageGoCycle` verbatim. The separate auxiliary property about individually essential capture stones is retained in the research packet. [Research CI4 receipt](evidence/ci4-receipt.json) · [Strong source-rule verification](strict/INDEPENDENT_REVIEW.md)

| CI4 source | Verified SHA-256 |
|---|---|
| SavageData | `4678e505927fc0e226183adb617e78a3f4eeb0c7d1d69d0d80c028b0b14cf531` |
| SavageReflection | `fa6ecc0d4ae4b312949ae0c61e64504e2efc750387360554813db5a18bd8c702` |
| SavagePrefix | `4d6a29558b2e1769e338dc961c849697e50ba10875105d516fc320cd2e17714b` |
| SavageConcrete | `1f8883f4affb23a5f42baac395cf42169a61fb4ee271315167ec8638190d056c` |
| SavageGo | `bcb3effa1cf05924f2baa3f6ea77c96c2a571b5a3128ce3fc687349542a2e5f5` |

Preflight 1 rejected the prior proof at lint for two globally scoped numeric options. The revised file places `set_option maxRecDepth 16000 in` and `set_option maxHeartbeats 0 in` immediately before each of 153 individual declarations. Removing only lines starting with `set_option ` from the prior and revised official proof files yields identical bytes with SHA-256 `e65fbe0830e87404332d8f066847f56f991773240e829ff040fad2753f6ac16e` under LF joining with no final newline. The complete revised file has SHA-256 `fb4966e993538eb4a535078b65373c607ce6613bb3f743c36bc31a7477162b8b`. [Prior lint verdict](official/evidence/ci1/proofs.verdict.json)

## Witness and verification boundary

On the $41\times12$ board, `reachBalancedLive` reaches the balanced live seed from the empty board using alternating singleton turns without captures. Two concrete moves lead from the seed through `entry` to `phase1`. The distinguished move there captures the stone at zero-based coordinate $(13,0)$. The next five certified moves return to `phase1`, including its Black-to-move flag and allowance of 51. In the two cycle positions with allowance five, the universal trap lemmas bound every legal alternative by two placements, including potentially winning alternatives. The four other moves use their entire allowance. The separate continuation proofs show that no cycle move annihilates all enemies. These conclusions use the original rule of simultaneous placement followed by enemy capture. [Strict witness](strict/certificate.json) · [Research proof body](evidence/ci4/SavageGo.lean)

The second official preflight used proof-branch commit `6bb1831971dce857aee15d8ad4bc863ed7d7db7d`. I recomputed both staged input hashes and the SHA-256 digest of the complete archive, `cf49b67f90e9df443b6794881120907b665ebb0091cff6865a91a884b009d478`. Statement lint, statement check, proof lint and proof check all exited zero. The accepted proof verdict identifies `OMA.solution`, its exact imported target, and the transitive axioms `propext`, `Classical.choice`, and `Quot.sound`. Its SHA-256 is `a5ed30ffc4563ef9598b028fe965c09d286c6837ad84b6f0b795399c37bcb323`. The statement verdict records that the translation requires human review. At this checkpoint the proof had passed preflight with the proposed statement staged locally and was awaiting the upstream publication process. [Proof verdict](evidence/official-ci2/proofs.verdict.json) · [Statement verdict](evidence/official-ci2/statements.verdict.json) · [Preflight receipt](evidence/official-ci2/official-preflight.json) · [Statement PR 182447](https://github.com/lefttosolve2/open-math-agents/pull/182447)
