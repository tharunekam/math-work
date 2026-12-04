Solves the registered step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2` with the canonical hypotheses and conclusion unchanged.

If 383 is absent, the upstream reduction leaves two cases according to whether 281 occurs. In each case a minimum residual prime gives a finite divisibility branch. The terminal-prime product bounds exclude the two initial states; the remaining small-prime argument gives the bound 414 for every other member except 127 and 383.

The sole submission file is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean`, SHA-256 `306ac29fcc17fefd63c8b83b0a807ff1d6b4d152b58b602373f0b41675393735`. Its `OMA.solution` declaration has exact type `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2`.

**Verification:** [full official checker receipt](https://github.com/tharunekam/math-work/actions/runs/47315390050), evidence commit `15df01cf628d0035a6ddf0c8b9c21c4f7db91c21`, checker base `5094ee7df3ba013e6d9327ba4a75e1a0e41df8d6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). Canonical lint and `bash tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean <verdict.json>` passed; checker exit 0 and verdict `accepted`. Reported axioms: Classical.choice, Quot.sound, propext.

This closes the stated reduction step of Erdős 1052; it does not claim the parent conjecture or prize.

The clean submission branch was verified at parent `5094ee7df3ba013e6d9327ba4a75e1a0e41df8d6` with tree `dd3f1072b04b8f0b8b0d588b5dd14643ee842382`; its only change is the proof file above.
