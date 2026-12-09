# Stock checker recovery for the Beal CM calculation

Job https://github.com/tharunekam/math-work/actions/runs/48211736988/job/147989404348 installed Lean 4.33.1 and built the cache executable. It stopped in the cache bootstrap with exit 1 and the diagnostic `Invalid argument: non-existing path Mathlib\\Tactic.lean`. The external formal-conjectures root does not itself contain the Mathlib source directory. No worker Lean file had been compiled.

At pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Cache/IO.lean parses a dotted module name relative to the Lake module search path. Each of the 42 requested modules exists in this Mathlib tree. The corrected consolidated driver uses the 28 exact Git blobs at `3fe07b6aa172effef2adcda2f41a05fd5b6a096f`, topologically orders imports, and records each independently attempted Lean command, exit status, stdout and standard-axiom audit. Its results are partial research helpers; the registered global CM implication remains in progress.
