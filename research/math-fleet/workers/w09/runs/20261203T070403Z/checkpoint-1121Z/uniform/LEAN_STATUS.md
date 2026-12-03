# Finite grid and hypergeometric formalization

The following modules compiled with Lean 4.33.1 in the shared isolated runtime. Their statements concern the finite-order and small-top-group parts of MO 121687.

| Module | Kernel-checked conclusion |
|---|---|
| TopOrder | Relative upper-set signed mass is equivalent to testing every nonnegative increasing function. Increasing likelihood multipliers, independent products of comparable positive measures, chain tails, product likelihood ratios, and removal of zero-weight points preserve the required order. |
| GridDP | A finite integer Bellman potential can certify nonnegative signed mass on all upper subsets of an arbitrary rectangular grid. The executable checker constructs a potential, verifies its inequalities, then supplies the rational UpperMass conclusion. |
| TopBox | The direct degree gap, using a factorial binomial function proved equal to Nat.choose, supplies an executable reference-grid test. Every accepted test gives rational upper-set order simultaneously in every active degree. |
| HyperBox | Adjacent hypergeometric recurrence, initial support zeros, and two affine reference-edge tests give likelihood transport valid for every n ≥ 229 in the specified middle-density interval. The same module relates the two hypergeometric normalization conventions and handles arbitrary actual single-dimension tests. |

The direct reference grid tests for g = 2,...,10 have been kernel-evaluated. The scope of a checked direct reference is all degrees d = 2,...,3g for the stored integer marginals. The independent cofactor and probability-domain hypotheses of the parameter lift are themselves finite decidable statements. The stable generic declarations are TopBox.middle_hyper_upper, TopBox.actual_hyper_upper_of_check, GridDP.upperMass_rat_of_check, and TopOrder.weighted_sum_nonneg.

The complete all-n target is a separate declaration. These component checks do not establish official acceptance. ComponentBox, FiniteBox, FastDP, SmallTop, CachedGrid, CoreBox and CoreResult subsequently compiled. The exact compressed finite geometry and independent audit are in TOP_FINITE_REFS.md. The compiled partial end-to-end conclusions include LargeNLowG.largeN_cert_2_10 (in namespace MO121687.TopBox) and the seven-dimensional middle q=0 smallCheck. The finite numerical certificates are being reflected separately for each record and degree. OrderReceipt.lean records the conventional three logical axioms for the basic order proofs.
