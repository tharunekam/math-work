# Exact motif regions and bounded coverage searches

The first two concrete polynomial certificates and their literal Vega mask/pivot bridges passed Lean in run 47408586966. The continuous selector and polygon lemmas are being checked separately.

The initial 9,200-region linear query and twelve-model adaptive refinement returned satisfiable models, not a target counterexample or a complete proof. The adaptive replay recorded 238 additional exact sufficient regions. A baseline audit found that the previous query had omitted the already-proved Mantel exclusions: 442 nonempty independent sets give 412 nontrivial anticomplete-fill guards, after discarding 30 maximal sets with empty remainders. All twelve earlier unrestricted models are covered by those omitted guards.

The strengthened 32-facet polygon query includes the proper Mantel family and returns unknown at the recorded bounded timeout for the unrestricted, alpha-at-most-7/20 and alpha-at-most-9/25 variants. No infeasibility certificate exists yet. The next search uses smaller polygon regions and fewer unformalized capacity clauses to reduce branching.

The archived catalog contains 1,840 graph motifs. Its generic graph-energy bridge and finite catalog validity must be checked in Lean before an eventual complete target proof can rely on the family. The main target remains open with one final proof hole.
