# Lean dependencies for MO 489584

## Exact statement and build

The registered module is `OMAStatements.S_mo_489584`; the target is
`OMA.S_mo_489584.main`. Statement SHA-256:
`445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9`;
Git blob `a8ebae40168d79b9e4967653916a8150b6326c22`.
A fresh upstream main fetch matched these bytes; see
`live-statement-binding.json`. The observation does not identify a main
commit SHA. The staged statement retains the upstream placeholder.
Accepted auxiliary theorems do not depend on that root declaration.

The pinned build is Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. All compiles use the exclusive
shared-runtime lock. An exit-zero development-module receipt is not an
official root-checker receipt.

## Accepted auxiliary modules

Every listed source has a matching successful receipt and standard-axiom
report. Source hashes below were read directly from the files at this
checkpoint. The named receipts bind the compiler log, local dependencies
and object hashes. A draft file without a matching receipt is not accepted.

| Module | Checked scope | Source SHA-256 | Receipt |
|---|---|---|---|
| `ProtectedCoinMasks` | Shared shortest-payment, rank-step, and conditional finite-mask protection | `957caa7148c736f4dfa389bd226fa13d1a1f052c1bcd7a5889eab2b509bce198` | `kernel-receipt.json` |
| `SeparatedCoinDigits` | Two opposite top runs admit a budget-preserving improvement | `5820a7ca9b7608c353fd0de380c780d9aeb9cf96f186219a5ef60bc7d11c37a3` | `separated/core-receipt.json` |
| `SeparatedCoinMasks` | A longer or tied signed-mask side can be chosen separated | `38a7dd9befb6d49e5be00d36ec377597bf0592a41682297eb4d1aef9de27e5da` | `separated/full-receipt.json` |
| `CoinDifferenceBound` | Positive denomination difference multiplicity at most two | `3ae1927734b6ffda535dabe6825f85e47219919b2f424bbadc268252a32d46c0` | `rank-two/CoinDifferenceBound-receipt.json` |
| `SidonAnnuli` | Finite square-interval counts and bin energy | `e7728564a10d427e3792ac4c4f5bb9ce7fb547501694a46ad30694080faec99a` | `rank-two/SidonAnnuli-receipt.json` |
| `SidonThin` | Difference bound forbids a uniform square-root counting lower bound | `ef2690d20e953b12be693f8e84ba69314948c8465764adb4ce582fe774996f1b` | `rank-two/SidonThin-receipt.json` |
| `NoTwoCoinRay` | Original hypotheses exclude every positive-step ray of two-coin payments | `dc7c7021241664102ff68da137ac4c0cf39d16f793eb06b178eb63a73a4ed045` | `rank-two/NoTwoCoinRay-receipt.json` |
| `FailedMaskTransfer` | First failure in a guarded descending mask yields a full ray | `4ca25fe7a4cf7dfb8908b88d6790c04ec5e1beeb126162775f0d41ec42bcb543` | `mask-transfer/transfer-receipt.json` |
| `CoinSignedCarryCosts` | Signed values, carry cost identities, meet and join closure | `c04a8c394bdc0ddb626c791a79ff30bece6962841d01542a367a169e38f74d98` | `exact-dual/CoinSignedCarryCosts-receipt.json` |
| `CoinSignedNeutralWalk` | Neutral cumulative band and primitive rational-price block arithmetic | `910d2e1f117ace1bb7ba084b6e606cbf167ef0af9a0d031134567de11cfe0db0` | `exact-dual/CoinSignedNeutralWalk-receipt.json` |
| `FiniteBinOccupancy` | Quadratic integer price and squared finite-Cauchy bounds | `e01719aed3e47394a5da445e5d0232a98382941fbb2dba7f32b4ce59432fb53a` | `bin-certificates/FiniteBinOccupancy-receipt.json` |
| `OneSidedPath` | Signed path values and guarded steps | `992530ff48e89cbbc8002bea60484f3e1fae142643d1ebbe7d9008672abbf2c7` | `one-sided-bridge/OneSidedPath-receipt.json` |
| `OneSidedProfile` | Conservative profiles preserve witness coverage and acceptance | `b6f259770dfa06f214aafabecb7b18387b9834dce5c6ad82e9d70789e81de5b5` | `one-sided-bridge/OneSidedProfile-receipt.json` |

The shared `ProtectedCoinMasks` module contains the earlier common
shortest-payment and rank-step bodies. Recovered standalone archive files
repeat some declarations and cannot all be imported independently without
consolidation. Source provenance is in `../archive/source-preservation.json`
and the credited historical checkpoint in `../README.md`.

## Paper route and remaining formal work

The complete paper argument is `../ROOT_PROOF.md`. The exact finite startup
is now complete: explicit heights through 79, a pressure slab through 327,
and the analytic tail from 328 join with room approximately
0.9864225891499762, strictly below one. The special height-four,
dimension-eight room is separately below one. The final independent audit
is `../joins/FINAL_CORRIDOR_AUDIT.md`. Older startup bounds in frozen papers
are historical statements, not remaining numerical obligations.

| Remaining formal step | Available paper/certificate evidence | Current owner |
|---|---|---|
| Quantitative fractional transfer | Now fully checked as `IndependentCoins489584.Corridor.fractional_ray_transfer` in module `FractionalCoinTransfer`. This row is closed; no ray-exclusion hypothesis is assumed. | Complete auxiliary |
| Exact signed-dual threshold and finite counter semantics | The full threshold is checked in `CoinSignedBalancedCore`, including equality. `CoinSignedCrossingCore` now proves the exact disjoint count and unpruned transfer semantics. The faster reset-block recurrence, evaluated counts and pressure certificates remain. | Algebra / Combinatorics |
| Hamming-ball, bin endpoint and weighted moment bounds | General occupancy, Hamming-window extremality, difference-pair budgets, endpoint/chord, volume recurrences and all-shift gap-price aggregation are accepted. Sharp rational weighted endpoint moments are also accepted. Actual reflected-window integration, weighted binary coefficient bounds and numerical gates remain. | Combinatorics / Root |
| Guarded signed witness for every odd word | Closed as an auxiliary: all eight modules through `OneSidedMasks` are accepted. `signed_masks_exist` gives the complete witness for every odd natural input and both anchor modes. Actual coin-payment binding is separate. | Complete auxiliary |
| Finite gate certificates and general corridor induction | Exact small and middle choices, pressure slab, sparse cone and high-height tail. `../joins/corridor-stitch-H80.json` is an exact paper certificate, not a Lean root certificate. | Integration after general lemmas |
| Registered conclusion and official checker | Original reductions, actual signed anchors, full signed comparison, conditional classification and generic corridor induction are checked. Concrete covering/tail certificates must establish the explicit budgeted-step premises. No complete Lean root exists yet. | Root |

No axiom asserting a missing corridor, count, universal signed witness or
registered conclusion is acceptable. The remaining finite computations must
be checked within Lean's trusted kernel or reduced to proved general bounds.
There is no official root verdict, root submission or observed upstream
landing from this run.


## Later accepted transfer and certificate checkpoint

The following seven modules now have matching successful receipts. These close
the full quantitative transfer and the concrete all-width bit-word certificates,
while leaving the original root integration and covering counts outstanding.

| Module | Checked scope | Source SHA-256 | Receipt |
|---|---|---|---|
| `FirstFailedPrefix` | Generic first nonoptimal prefix without exponent or ray guards | `00dbb3b49f66c8b77e565097691a6cec4da481866568e4e385de83b0e57c75af` | `mask-transfer/FirstFailedPrefix-receipt.json` |
| `FractionalCoinTransfer` | Full quantitative fractional-ray transfer, including exact travel and dimension/rank bounds | `a1c1a1b7d241aa0bc416be81a7fb6c7ad1b82f9af8912b720e09a6651fb65032` | `mask-transfer/FractionalCoinTransfer-receipt.json` |
| `BinaryHammingVolume` | Finite Hamming-ball cardinality, Pascal recursion and volume attenuation | `e0b1c40460e9506b95d78178bb2d07d95cbf46d04c8082a2ed4374c83ed6a257` | `bin-certificates/BinaryHammingVolume-receipt.json` |
| `EndpointBinMoments` | Nested windows, endpoint moments and exact no-cover gates | `9cefb86158cfeaedbc864917f94da91034bee2790ef4f9ba5a5ceb673b323533` | `bin-certificates/EndpointBinMoments-receipt.json` |
| `OneSidedMachine` | Generic finite-book induction yields guarded paths for every odd bit word | `eaab820a36c3e892baaf51cf49dc0e94703a2f22bb409785e344b42688c477ee` | `one-sided-bridge/OneSidedMachine-receipt.json` |
| `OneSidedUnmerged` | Kernel-checked 729-row double-anchor recurrent book | `497554e80e12b14ff1080e4fdba84c06da0957872f501ace2c30b047ddd682ab` | `one-sided-bridge/OneSidedUnmerged-receipt.json` |
| `OneSidedMerged` | Kernel-checked 1,047-row single-2B recurrent book | `0bf330c72d6019a0ebf87fe1d16eaff931461d395c65ff1006a799e5a9690adf` | `one-sided-bridge/OneSidedMerged-receipt.json` |

## Later complete interfaces and root-reduction checkpoint

Six further modules have source-bound successful receipts. They close the full
threshold, full natural signed-mask interface and original-hypothesis reductions.
The complete root and its covering certificates are still in progress.

| Module | Checked scope | Source SHA-256 | Receipt |
|---|---|---|---|
| `OneSidedWitness` | All-word witness extraction and rank-depth guards | `c352b821ddc164d435f18cb1cc58b3a2b9fc6b0edbf238f714e954ef74bde85b` | `one-sided-bridge/OneSidedWitness-receipt.json` |
| `OneSidedExponents` | Natural odd inputs and descending signed exponent masks | `53f9add521f69d8fc633e1650be05044109571f86e6df44491763a648a06157c` | `one-sided-bridge/OneSidedExponents-receipt.json` |
| `OneSidedMasks` | Full SignedMasks interface for every odd input and both anchor modes | `f89cbb3e54cb317b658458ac7502bd092f7df871ce34839ba12192f994915e07` | `one-sided-bridge/OneSidedMasks-receipt.json` |
| `CoinSignedBalancedCore` | Exact balanced signed-cost threshold, including equality | `d994e84902f10f05836050d5bc3c41df9e7a23e8faccc849e39f1997af779437` | `exact-dual/CoinSignedBalancedCore-receipt.json` |
| `CoinRootReduction` | Original first-departure, odd-scale and actual aligned-center reductions | `f4e4aa7633facecb9180ba4d5f4e73daf8b01347fceeae8f5d0612d9c8d0fb94` | `root-assembly/CoinRootReduction-receipt.json` |
| `CorridorBinArithmetic` | Difference-pair budget, Hamming-window, endpoint/chord and efficient volume bounds | `2f112af7891312cafd70f04043977769e5218e4609996ba071ad0bac9565c78e` | `bin-certificates/CorridorBinArithmetic-receipt.json` |

## Later counting and conditional-classification checkpoint

The following six accepted modules bring the saved total to 32. The root
classification now follows from explicit budgeted-corridor certificates;
those concrete certificates are still being completed.

| Module | Checked scope | Source SHA-256 | Receipt |
|---|---|---|---|
| `GuardedCoinBridge` | Actual positive anchors and guarded shortest-payment comparison | `40e6d152d593442b094916eef6fbf7135e1f21d1d65e9d80192bf37c0687e44a` | `root-assembly/GuardedCoinBridge-receipt.json` |
| `CoinCorridorReduction` | Full signed-mask binding, conditional classification, lexicographic corridor induction and weighted endpoint moments | `e6dc191f10c9eb3008a62166445928944ff9ae2baef25788109f2c040e016371` | `root-assembly/CoinCorridorReduction-receipt.json` |
| `CoinSignedCrossingCore` | Exact disjoint rational-price counts and unpruned lex transfer semantics | `c1b493baee40bb36c28bb5217913a434cfde72faba05cddeeb2fbb35fbd64e37` | `exact-dual/CoinSignedCrossingCore-receipt.json` |
| `AllShiftBins` | All sliding-bin incidence, gap-price and normalized pair-multiplicity identities | `8dfa0c5ae002de89110b5fde076e092e70af369b8945cfc1a9df1763d6d53497` | `bin-certificates/AllShiftBins-receipt.json` |
| `GateEventEnvelope` | Residual/right-endpoint event envelopes and finite valuation bounds | `937f657607488ca1c5058552a8b3fa72e78f3ffe770279bb04a40ccb87ba63cc` | `small-gates/GateEventEnvelope-receipt.json` |
| `GateSmallSupport` | Finite run reader, physical two-coin masks and short-gap witnesses | `62a4481257ea497a7df4b466e79d36e0ae9658c54d46a624a8cb28a89664b840` | `small-gates/GateSmallSupport-receipt.json` |
