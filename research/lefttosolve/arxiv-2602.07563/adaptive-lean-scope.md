# Exponential clock minima and adaptive column selection

Under the product law of a designated exponential clock of rate $a>0$ and finitely many competitors of rates $r_i>0$, the first arrival has law $\operatorname{Exp}(a+\sum_i r_i)$. Restricting to the designated clock winning scales this time law by $a/(a+\sum_i r_i)$. The same factor holds jointly with an independent background observation. The finite competitor set may be empty.

For finitely many independent columns with this same clock profile, observe every column minimum and any independent background. Choose a column measurably from those observations. Restricting to the designated clock winning the chosen column scales the entire joint observation law by the same rate fraction. The selection may depend on all observed minima. The resulting identity applies to arbitrary measurable test events, including restrictions on observable costs.

The pinned Lean 4.33.1 run 47297634795, job 144921003149, compiled ExponentialMinimum.lean and AdaptiveRace.lean on math-work worker commit 16427bc0fa461107bdaac602bc407fda17358cc7. The log records all thirteen named axiom checks, permitting only the standard axioms propext, Classical.choice and Quot.sound. Both modules compiled. The overall workflow failed on independent statements in GhostVolume.lean and ObservedMatching.lean. The log extract is bound to SHA-256 7b26c4226971a2ba6a14dfa9a43e2e369dd1b48c14b01091d5d9c15673c12d09.

These two modules prove the probability identity for any observable selection. The matching-specific row split and selection, finite ghost-rate limit, full recurrence, and unrestricted zero-free disk are further obligations. The previous complete 57-declaration run 47294044771 has independent evidence in ROOT_57_CHECKER_EVIDENCE.json.
