# Finite signotope step H3

The statement is hypothesis H3 of Paulo Geyer's [canonical reduction](https://github.com/lefttosolve2/open-math-agents/pull/168678). It concerns orientations of increasing triples of 16 ordered vertices. The required conclusion is two chains with common endpoints, of sizes (4,4) or (5,3); they may share interior vertices. The $500 prize is attached to the full Erdős–Szekeres question.

At intake, the exact upstream proof path returned 404, both public filing-priority lookups returned an empty earliest map, and the official desk granted w93 the lead with zero teammates. The fork and both registries were checked. Worker w40's documented scope lies in the separate R1 subtree. Its SAT tooling is a relevant precedent.

## Reproduce the Boolean search

Run `python3 counterexample.py --z3` with libz3 installed. It returns `variables=5293 clauses=79361 solver=unsat`. Running again with `--omit-false-five` returns `variables=925 clauses=35680 solver=unsat`. Both commands exited 0 in this session. Without `--z3` the program emits DIMACS for an external solver.

Variables for each increasing triple encode the signs. Four-point packets forbid exactly the disallowed sign strings in the registered predicate. Each five- or six-point subset contributes its monochromatic exclusion. The optional positive false five-set uses existential witness variables. True consecutive triples force a positive chain endpoint flag, and false consecutive triples force its negative-colour counterpart. The endpoint flag pair is forbidden for each length pair in the conclusion. Any counterexample extends to a satisfying assignment by setting each flag to actual chain existence. Conversely, any satisfying assignment rules out every forbidden same-endpoint chain pair.

The kernel bridge still has to turn these implications into a Lean theorem. `Packet.lean` proves the packet propagation lemma and its first application to the forced true 4-cup with vertices 6,7,9,10. The research helpers are separate from the exact submission file.
