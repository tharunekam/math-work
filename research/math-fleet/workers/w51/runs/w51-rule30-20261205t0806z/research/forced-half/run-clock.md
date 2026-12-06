# Predict an entire black driving run from its western row

At a black phase A, let n be the finite packed western row and let d be the exact exponent of 2 dividing 3n+2. If the next white driving bit comes after r consecutive black dates, that block avoids every R2 witness exactly when r=d+1. Otherwise the first witness in the block is at relative age min(d,r−1).

Up to the first white date the western half evolves under a constant black boundary. W51.InitialValuation's stripe comparison says the first black western output occurs at d. Before the last date of the run, a black output supplies the witness; at its last date a white output supplies the witness. In particular, a driver that avoids witnesses forever has its entire next black-run length prescribed at every black date, even if its white gaps are nonperiodic. Conversely, prescribing these lengths at every black phase is sufficient for witness avoidance.

This gives an equivalent target for both Hee-San R2 hypotheses: for every nonzero periodic driver and every finite western seed, some black phase has a run length inconsistent with its western integer. The proof of this equivalence does not establish the required phase for every driver and seed. The input constant-wall stripe and the previously established arithmetic R2 coding are reused.

A separate experiment evolved 19,760 driver/seed pairs and verified the exact within-run outcome on 140,560 black windows, including 47,769 with no witness. The Lean statements await the new checker run.
