# Verified single-period finite sieve

The source at [commit 60aba047](https://github.com/tharunekam/math-work/tree/60aba04739f1fe82fa644a8a0c6b5fa463980fbe) passed [run 48462483658, job 148866058209](https://github.com/tharunekam/math-work/actions/runs/48462483658/job/148866058209). Session `sess-20261210-0037-a639` verified the 35 modules and their original count and square-coordinate contracts on Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Mathlib was pinned to `0df444a360eaa60ab8c11dca51a86af692955474`.

[The source](project/lemmas/SunFullPeriodA639.lean) supplies the uniform counting result for every forbidden assignment. It then establishes the distinct positive residual lower bound for the full-period window in the original square coordinates. The [two fixed declarations](project/SunFullPeriodA639Contract.lean) retain the size condition and finite cutoff 9239. The handling of larger prime obstructions and of smaller inputs remains open. This is a research helper verification, with no registered conjecture submission.

## Evidence

All 88 commands exited 0. [The original receipt](receipt.json) binds the sources, flags, times, stdout and stderr. The final source and exact contract compiled with empty output in 3.718 s and 3.675 s. The [raw named audit](named-theorem-audit.stdout) contains 562 information messages for 279 public source theorems and two fixed contracts. The 18 earlier inline reports agree. All reported axioms lie in the standard set of propext, Classical.choice and Quot.sound. The final command `leanchecker --fresh --verbose SunFullPeriodA639Contract` exited 0 in 1,606.830 s. [The raw replay marker](complete-closure-fresh-kernel.stdout) names the contract module.

The [independent audit](independent-audit.json) recomputed all 176 command stream digests, 46 compiled-object digests, 271 member checks, source bindings and named declarations. It also recomputed the 575 minimal prime orders. The original receipt matches the job log. The [full archive manifest](artifact-member-hashes.json) covers every member. All readable members are included here, and the compiled objects are in the original ZIP.

## Reassemble the original artifact

Artifact 16364132855 is 19,704,490 bytes. [The parts manifest](archive-parts.json) records all offsets, hashes and the digest of the original ZIP. In this directory run

```sh
cat artifact.zip.part-00 artifact.zip.part-01 artifact.zip.part-02 > artifact.zip
python3 independent-audit.py artifact.zip --bytes 19704490 --sha256 0ce32f40ad03af2ba70554564a4710593726e786e22e0bb7b90c6dba8f6e5074
```

The included SHA256SUMS applies to the files inside that ZIP.
