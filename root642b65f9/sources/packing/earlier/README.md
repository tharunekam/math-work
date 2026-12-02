# A350417 verified research checkpoint

This packet concerns all 61 published maximum-height values for packing distinct integer-sided squares in a strip. The original source is https://oeis.org/A350417. It is not a complete Lean proof of the maximum-height conjecture and has not been submitted or accepted upstream.

## Verified parts

`A350417AllLower.lean` is self-contained and kernel-checked. It proves that each listed height at widths 1 through 61 is attainable in the continuous-coordinate, axis-aligned, no-void packing model. The explicit witnesses contain 875 square placements and cover 1,891 unit columns. The numerical aggregate uses only `propext`; the geometric theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry` or `native_decide` in this proof. Read `A350417LowerREADME.md` for exact versions, scope and the successful compiler invocation.

`A350417Checker.lean` proves the general real-coordinate extraction and clipping lemmas, slab normalization, and soundness of a finite rejection search. Its included small upper-bound example is checked; it does not supply all 61 upper-bound computations in Lean.

`computational-verification/` contains the independently replayed C++ exhaustive searches for every listed upper bound and the complete witness data. They visit 2,789,102,290 states in total, with 632,914,701 at width 61. These computations are reproducible exact-integer evidence, but are not kernel-checked Lean computations. The source table and basic search approach predate this work; see that folder's attribution and reproduction instructions.

## Outstanding work

The upper-bound computations still need a compact, practical Lean certificate or proof. A new unordered event-scheduling relaxation is under investigation; no result from it is asserted in this checkpoint.

`statement-draft/` is a source-faithful replacement statement and review explanation for the existing deficient registration. Its single intentional `sorry` belongs to the unproved main conjecture. It is a registration draft, not a solution. It is kept separate from the fully checked lower-bound proof.

The standalone lower file uses Lean's native `module` and `public import` format to avoid loading private transitive module data. The current OMA proof-file linter does not accept that header format or diagnostic axiom-print commands. A future submission therefore needs appropriate packaging against an accepted source-faithful statement, then the official checker and independent review. No official-checker or canonical-acceptance claim is made here.

The prize research in this session concerns a different problem, Sun's prime/Pell conjecture. No cash prize has been verified for A350417.
