# Coverage of the 45-site catalogue

This packet reconstructs the 2,892 witnesses listed in R2.H3.R1. Its exact H1 asks for inclusion of every 23-site subset of the 45 positions that avoids four-term progressions. Both computations compare the complete sorted list of integers with the list in the registered Lean expression. The companion H2 bounds the opposite half for each listed word.

## Parity decomposition

Separate positions by parity. Even steps stay on one side. Odd steps put two sites on each side. For each possible division of the total 23 between the sides, enumerate all internally admissible words on the smaller list. A pair on the other side becomes forbidden whenever both sites of the fixed side of its progression are occupied. Internal progressions on the variable side are recorded as four-site constraints. After receiving two occupied sites, a four-site constraint forbids its remaining pair. After three it forbids the fourth site.

For a partial choice, greedily partition the remaining sites into classes of pairwise incompatible sites. An extension picks at most one from each class. Visit candidates in reverse class order. Once the number of remaining classes falls below the number of sites still required, discard that branch. Each feasible extension belongs to the branch of its last candidate in that order. This proves both exhaustiveness and uniqueness. The five viable parity splits yield 106, 866, 1,466, 432 and 22 words. The search visits 551,936 nodes.

## Three independent 15-site boards

One residue class modulo three must contain at least eight occupied sites. Its 15-site board has 1,373 legal words of weight eight, 228 of weight nine, and two of weight ten. It has none of larger weight. Fix each such word in each of the three classes. Discard progressions with a fixed unoccupied site and remove fixed occupied sites from the remaining constraints. Crossing progressions give forbidden pairs and triples. Internal progressions give four-site constraints. The same class-count bound enumerates all compatible completions. Assign each completed word to the first class with at least eight occupied sites. This independently counts exactly 2,892 physical words after 3,333,858 nodes.

Run `node verify.cjs` from this checkout. The computation is independent of the original parity meet-in-the-middle implementation in catalogue-r2-h3/enumerate.mjs. The original reduction, catalogue and authorship stay pinned to commit 72e5412434e5918d8290e3f7976a9788a90cfd25. The exact Lean H1 still requires a stock verdict.
