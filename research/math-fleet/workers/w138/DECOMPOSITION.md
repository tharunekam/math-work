# The seven-pin sixteen-point case of Erdős 107

The target is the H1 child of the R2 split whose canonical source blob is `3462c696acc98632d11eea31cf014a0d1b1068fb`. Its claim predates this proof work at `d61fd645e28f93d69c3bebf077072a25c299cd10`. The upstream input checkout for this decomposition is `78246617f50fb7e836f219d558f1f072e9df604d`.

There is one Boolean variable for each increasing triple of the sixteen ordered indices, giving 560 variables. Each increasing quadruple must satisfy a signotope packet relation. The central signs at (6,7,8), (7,8,9), (6,7,9), (6,8,9), and (4,5,6) are respectively true, false, false, false, and false. This child also fixes (7,10,11) and (5,7,9) to false. Its two alternatives ask for true and false chains sharing both endpoints, of sizes (4,4) or (5,3) in the canonical ordering. The hypotheses exclude five true points and six false points and provide five false points.

1. Instantiate the existing geometric clause encoding with exactly these seven signs. Compare literal indices and signs with the named canonical argument. Generate a finite contradiction certificate under the negation of both joined-chain alternatives and independently replay every inference. Keep the original clause ordering available for a reproducible check.
2. Connect this instance to the exact Lean definition of `joined`. Build explicit finite vertex sets with the same lower and upper endpoints, establish each cardinality, and discharge the required consecutive-triple colors using the quadruple hypotheses. The related W93 certificate is for a different sign pattern. Its Lean checking machinery and general geometric lemmas may be reused with attribution.
3. Assemble a single source defining `OMA.solution` at the registered target. Check the untouched upstream lint and Lean kernel against the pinned statement, record the source hash and axiom report, then replay from the actual clean fork commit before filing. A SAT countermodel, a proof-size limit, or a checker failure must be recorded with its exact scope.

The skeleton has one unfinished proof. Neither a solver success flag nor a result on a sibling case establishes this claim.
