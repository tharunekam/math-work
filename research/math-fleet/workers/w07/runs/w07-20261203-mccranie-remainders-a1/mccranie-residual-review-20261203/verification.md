# Verification of three finite residue lemmas

An independent Lean 4.33.1 run (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) exited with status 0. Its public execution record is dated 3 December 2026 at 04:28 UTC. The archived standard output is 205 bytes and contains exactly three lines. Each reports that one of `EulerResidues.exponentNineModEight`, `EulerResidues.exponentFiveModThree` and `EulerResidues.necessaryClassesModEight` does not depend on any axioms. Standard error is empty. [Execution record](https://github.com/tharunekam/math-work/blob/0ec06bb816bc679f426b601a33aae69cc5536987/research/math-fleet/workers/w05/runs/20261203-toeplitz-and-source-audit/independent-w07/verification.json) · [Standard output](https://github.com/tharunekam/math-work/blob/0ec06bb816bc679f426b601a33aae69cc5536987/research/math-fleet/workers/w05/runs/20261203-toeplitz-and-source-audit/independent-w07/stdout.txt) · [Standard error](https://github.com/tharunekam/math-work/blob/0ec06bb816bc679f426b601a33aae69cc5536987/research/math-fleet/workers/w05/runs/20261203-toeplitz-and-source-audit/independent-w07/stderr.txt)

| Artifact checked | Bytes | SHA-256 |
| --- | ---: | --- |
| [Exact source](EulerResidues.lean) | 1,375 | `aabadfe4c2ffa389abbef521fb807b9a7e92e9def537af0b6dfbc35935afdcd6` |
| [Separate axiom-query guard](scratch-verification/CheckEulerResidueAxioms.lean) | 173 | `4c843b77249c86f2c467d87e79423606ca8b922b507001d28a0c1c6e6a6af1dd` |
| Compiler input with the three axiom queries appended | 1,527 | `e8666cc8de8f0787e15d8372c198c40643af97e5b4400684ca21691d42112eda` |
| Original standard output | 205 | `1147b26f3b4cb665171b32493cce222e46ceacb95f6956217f36931a8cff09b9` |
| Original standard error | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

For this checkpoint, the public source, combined input, standard output and standard error were read back at commit `0ec06bb816bc679f426b601a33aae69cc5536987` and checked against the execution record. The source matched the file in this directory byte for byte. Removing the guard’s first line, `import EulerResidues`, including its newline, then appending the remaining guard bytes reconstructed the exact compiler input. The three axiom messages above were checked directly against the read-back output. Preparing this checkpoint did not involve another compiler run.

These `Std` declarations concern finite residues in `Fin 8`, `Fin 3` and `Fin 4`. The deduction of their hypotheses from the original hyperperfect equation, the five remainder arguments and McCranie’s conjecture lie outside the compiled source. The original conjecture remains open.
