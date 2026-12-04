# Compact Kaprekar coverage development gate, attempt 02

Six independent jobs use the same frozen Lean/Mathlib runtime. KnownFamily,
ThresholdAdapter, ConditionalNoNineAdapter, and ConditionalClassifyAdapter each
have a 180-second ordinary Lean cap. NoNineArithmetic and ClassifyEightArithmetic
each have a 600-second cap. Separate jobs publish early diagnostics without
waiting for the two arithmetic searches. A failure does not cancel other jobs.

The initial full 2,069-constraint helper timed out at 180 seconds. That was a
feasibility limit, not the official checker's 1,800-second proof limit. It is not
rerun here. KnownFamily's actual beta/cast errors are addressed by explicit
reduction of the family predicates before omega.

Both conditional adapters assume their arithmetic exclusions explicitly.
Compiling them proves the implications only. Neither solver UNSAT output nor a
conditional adapter replaces a kernel proof of the arithmetic exclusion.
The recovered prior reduction remains research input, not a canonical registration.
The independent threshold regression corroborates 46,758 finite cases; it is not
an unbounded proof.

No official checker is invoked and no reduction, statement, or catalog is changed.
All result files retain official_checked=false and coverage_complete=false.
