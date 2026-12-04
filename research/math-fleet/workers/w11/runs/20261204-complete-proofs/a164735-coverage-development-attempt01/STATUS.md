# Kaprekar coverage development gate

This packet checks two exact research files with the pinned Lean and Mathlib runtime.
Each ordinary Lean invocation has a 180-second wall-clock limit. All compiler JSON,
standard error, invocation records, source hashes, and positional axiom reports are
preserved. The original source is archived unchanged; the separately archived exact
compiler input appends only the development marker and axiom-print commands.

No official checker is invoked. No new statement, reduction, or catalog entry is
created. Every result retains `official_checked: false` and `coverage_complete: false`.
A helper compile cannot establish the registered coverage theorem by itself.

`KnownFamily.lean` reconstructs natural parameters and their width from the three
arithmetic family predicates. `CoverageArithmetic.lean` asks Lean's proof-producing
`grind` tactic to refute the exact unbounded integer constraints exported from the
archived bare-cycle SMT query. The external UNSAT report is only research evidence.

Even if both helpers compile and use only the allowed ordinary axioms, the formal
bridge from canonical live histograms to every model hypothesis and an exact H1
submission through the unmodified official checker still remain.
