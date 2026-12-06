# Exponent-pair proofs on Mathlib 0df444a3

The five-eighths reduction uses four analytic estimates. The two files in this directory supply the van der Corput B-process and the corresponding critical-line estimate. Their inputs come from the 38-module Expdb dependency graph at `b6152785cc500eb1cb893d6799883d1f5aaff41b`.

Seven modules carry proof adaptations for the target Mathlib interface. Two use its current name for set membership. Four proposition proofs use the local instance bindings prescribed by the target library's `haveILetI` linter. The manifest records the original and adapted hashes. The source map records each edit in both complete and shortened versions.

Run `python3 reconstruct.py RESEARCH_DIRECTORY OUTPUT_DIRECTORY` to reproduce the five submission files. All five require their unmodified upstream checker verdicts. The four child paths depend on canonical registration of the parent reduction.
