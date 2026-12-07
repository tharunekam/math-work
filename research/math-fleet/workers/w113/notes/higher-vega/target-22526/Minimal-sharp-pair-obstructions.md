# Two sharp-face joins obstruct the raw mixed-coefficient method

On original U2, adjoin just two extra generators to the ten sharp generators. The following classification holds for the three pairs drawn from ray IDs 45, 219 and 269.

| Additional generators | Result for a common affine half selection on all twelve generators |
|---|---|
| 45 and 219 | A raw coefficient exceeds the target. The exact dual lower ratio is 4069387/4000000. |
| 45 and 269 | A raw coefficient exceeds the target. The exact dual lower ratio is 3561477/3500000. |
| 219 and 269 | Seven true common tables satisfy all 78 coefficients. The two new diagonal gaps in units of the target are 47/1568 and 11/392. |

The negative results allow arbitrary correlated, real-valued physical halves. Use the endpoint-preserving two-coordinate rounding argument and the mandatory sharp-pair equality constraints in `Universal-common-table-obstruction.md`. At each new generator an optimal scalarized pair objective can also be attained at a joint pair of boxed endpoints: conditional on the full original draw, round independently at the two generators. The linear mixed terms keep their expectation and each diagonal can only decrease. Equivalently fix one half and round the other, then reverse the roles. The positive rational dual may therefore be checked exactly on every discrete joint assignment.

The exact verifier enumerates all 160 necessary sharp endpoint patterns. For the first pair it tests 10,465,280 joint assignments against eight positive dual terms. For the second it tests 22,579,200 joint assignments against eleven. The two nonsharp generators are minimal relative to the fixed ten sharp ones: each individual one already admits a common-table extension to the entire sharp hull in the original generator-join certificate. A method verifying raw mixed coefficients cannot generally handle every pairwise extension, even though the sparse-half inequality itself can admit other proofs.

On the third pair the independent twelve-site energy check reconstructs all literal capacity boxes and every pair, including the twelve diagonals, with exact rational arithmetic. Strict sparsity holds whenever either of the nonsharp generators has positive weight in the presentation.

Run `python verify_joint_sharp_pair_obstruction.py sharp-pair-obstruction-45-219.json`, likewise for the 45–269 certificate, and `python verify_joint_sharp_pair_positive.py joint-sharp-pair-219-269.json`. Each output has a separate registered readback. [Original one-generator extensions](https://github.com/tharunekam/math-work/commit/5d0529081ab9045d0afb0752b439e18b57b8ca38)
