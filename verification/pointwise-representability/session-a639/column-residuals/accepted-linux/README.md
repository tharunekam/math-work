# Verified aggregation of the Sun residual columns

The [source commit](https://github.com/tharunekam/math-work/tree/8c92204ab8631359e9101c5a001fd2d0a2466802) was checked in [run 48458961421, job 148854167360](https://github.com/tharunekam/math-work/actions/runs/48458961421/job/148854167360). Session `sess-20261210-0037-a639` assembled and verified this conditional part of the Sun argument.

## Mathematical scope

The [column theorem](project/lemmas/SunColumnResidualsA639.lean) combines lists of at least R distinct admissible first exponents per selected column. It proves that positive residuals from distinct feasible pairs cannot collide. For a common parity choice, the resulting list contains at least 2R distinct residuals when n is congruent to 1 modulo 3 and at least 9R otherwise. Every residual is positive, congruent to 1 modulo 4, and either indivisible by 3 or divisible by 9 but indivisible by 27. The proof preserves the input predicate on each residual.

The precise hypotheses of `parity_residuals` include M ≥ 11, n % 4 ≠ 0, 8 × 9^(M+1) < n, and the stated per-column existence and size condition. That last condition remains an input. This proof does not resolve the registered conjecture.

## Evidence

Both [SunThreeColumnsA639](project/lemmas/SunThreeColumnsA639.lean) and [SunColumnResidualsA639](project/lemmas/SunColumnResidualsA639.lean) strictly compiled against Lean 4.33.1 using only Init and the local dependency. The compilation streams were empty. Every one of the ten recorded commands exited zero.

| Stage | Seconds |
| --- | ---: |
| Three-column source | 0.437 |
| Residual aggregation | 1.099 |
| Named type and axiom audit | 0.198 |
| Full fresh kernel replay | 44.220 |

The [audit output](named-axiom-audit.stdout) records all ten public theorem types and axiom sets. Every dependency is among `propext`, `Classical.choice`, and `Quot.sound`. The [final replay](complete-closure-fresh-kernel.stdout) ran `leanchecker --fresh --verbose lemmas.SunColumnResidualsA639` once over the whole import closure. It used Lean's own kernel.

The [original ZIP](artifact.zip) has 316,540 bytes and SHA256 `c8688af165d4062f7c5204b416f4064542fd8044bbdbd8e656992a6ccb05ef3b`. This directory contains all 30 unmodified ZIP members, including both compiled objects, the [original receipt](receipt.json), and every command stream. The [independent audit](independent-audit.json) confirms the original source and object hashes, exact report names, approved axiom sets, all 20 stream digests, and agreement of the archived receipt with the [job log](job.log). The run used [this workflow](workflow.yml) and [this verifier](committed-harness.stdout).
