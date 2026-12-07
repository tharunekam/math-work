# Eight-point orientation and convex pentagons

Matt Dorman's reduction asks for a five-element subset of eight ordered points whose orientation is consistent for every chord through a fixed intermediate point, under a four-sign packet condition and exclusions of a four-cap and a five-cup.

A sufficient local condition for the five-element subset is that every four-point subset has equal first and second face signs and equal third and fourth face signs. Holding the middle point fixed and varying one endpoint at a time proves the chord condition. The absence of a four-cap gives a positive face on each four-element subset.

The finite calculation uses one orientation sign for each of the 56 triples and an indicator for each of the 70 four-element subsets. The 840 clauses for local packet consistency and the indicator definition, 70 cap exclusions and 56 clauses denying a five-element all-convex witness give 966 clauses. An actual counterexample would satisfy them all. A certificate must prove the exact resulting finite formula unsatisfiable, with its soundness checked against the registered Lean statement. The general sharp-threshold conjecture and its cash prize are separate from this finite leaf.

The dependency preflight reads each pinned upstream parent by its Git blob and compiles its imported reductions. The proof author of the earlier nine-point sibling will be credited if existing certificate-checking infrastructure is reused. All finite proof obligations and whole-file stock verification remain pending at this initial checkpoint.
