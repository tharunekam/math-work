# Next prime 11 in the exponent-seven balance

The named target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H2`, from @alanaut24’s next-prime reduction. This directory contains research on its 11-present branch. The full target remains open.

* `PeeledCore.lean` derives the exact residual support after peeling 5, 7 and 11 when 17 is absent. Its proof reuses @PianothShaveck’s residual weights from PR 40581. Removing the three primes cancels a common factor 18 and leaves coefficient 10395, binary shift 13, and two units of ternary valuation. The seed-floor condition survives unchanged on the smaller support.
* `PeeledSupply385.lean` uses the three no-seed clauses and the peeled balance to force 385 to divide the product of the remaining successors.
* `SeedFloorSupply.lean` makes the uniqueness constraint quantitative for each low residual prime. `SeedFloorCut.lean` uses the floor to derive an edge from the largest element of any nonempty low subset to a support member outside it, with r+1 ≥ 2q.
* `PriorSeventeen.lean` supplies the canonical odd restored context to the credited 173-piece checker. The existing both-present proof is @Saevarl’s PR 58439, which explicitly constructs the bound 255. The proposed extension only concerns the hard 17-absent alternative.
* `priority-review.json` records the archived source audit and prior work by @Saevarl, @PianothShaveck, @Raimo33, @PastaPastaPasta, @jaredwilder and @jbhooper9000.
* Run `python check_local.py MODULE.lean` inside the supplied environment to obtain the module's exact exit status, compiler output, source hash and proof audit. Compilation attempts were in progress when this checkpoint was prepared.
