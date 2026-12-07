# Exact finite-16 refutation

The candidate imports the pinned reduction defining the target and proves its exact first branch. The final source keeps all four official witness alternatives. It has 320,469 UTF-8 bytes and zero proof placeholders.

The independent certificate has 742 original clauses, 200 learned clauses including the empty clause, and 4300 chronological unit implications. The original clauses come from ten fixed literals, instantiated four-point packet axioms, and the negations of the four witness predicates. The generator also found a satisfying model after deletion of any single vertex in the induced 15-vertex instance.

The Lean source supplies each original clause as a mathematical implication and reconstructs the learned clauses using classical contradiction. Shared global literals and ordering inequalities are proved once. The final theorem needs no external SAT solver, tactic oracle, custom axiom or supplemental import.

```bash
node replay.mjs independent-rup.json
```

A native Lean and official checker receipt must be recorded separately before publication.
