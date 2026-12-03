# A203278: complete square-power row-sum proof

This run preserves the previously checked whole-target proof and adds a fresh execution of the unchanged original checker against the actual GitHub candidate `677565a29744550c4a07f0dd77aaad4c53f5d8a6` on current main `099ae122fa4a4055418e03952e297907267d30a4`.

For every odd prime p, the row with index (p-1)/2 has sum congruent to 2 modulo p. The proof constructs the square-power polynomial family, proves both endpoint entries are 1, proves every interior entry is an integer multiple of p, and sums the entries. It reuses and credits the existing square-denominator results in A202367 and related polynomial machinery. This is a derived whole-statement closure, with no additional independent-discovery claim.

The prior packet remains unchanged and binds its older local candidate. The separate current-head packet contains actual new invocation records, complete logs, the original statement guard, the actual accepted verdict and a separately scoped receipt binding. Public metadata copies explicitly disclose their path/label redactions and original hashes; proof and compiled-source bytes are unchanged.

The complete previous worker checkpoint is preserved in `prior-state.json`. Existing exclusions and unrelated backlog remain in STATE. This evidence checkpoint does not assert a proof PR, hosted CI acceptance, merge, or leaderboard credit; those require later observed remote results.
