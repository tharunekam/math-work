# Prime-power estimates for the rational elliptic-curve L-function

The registered goal is `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1.H2` in the reduction by @Oceanswave. Its sibling is the analytic Euler-product criterion.

1. Recover the coefficient estimates in the accepted `HasseWeilR1H1.LFunction_rat_props` proof. Its local Euler factors give the elementary bound at every prime and a Stepanov estimate at sufficiently large primes.
2. Extract the two components of `E.LFunction.IsMultiplicative` to give the normalization at one and the coprime-product identity.
3. Use the witnesses `900` and `36` for the threshold and constant in the weak Hasse estimate, with the same coefficients and all exponents as the registered statement.
4. Run the stock kernel, axiom, replay, and lint checks on the single target file and save the source digest, base, commands and output.

The canonical arithmetic proof is by @yhay81, adapted by @alex036, in `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean`, Git blob `f337f7911a56addcf03f40ddef7eaafd29ce220d`. The accepted source identifies its earlier provenance as PR #31794 and the Apache License 2.0. The worker will retain that credit and apply its arithmetic lemma to this registered branch.

The prerequisite Git blob is `b082abdd8ae1a282ba0fd78416d381594f687f60` on upstream base `14aa6c8578db4df935597e2ab40ffd789c559cdc`.
