# Fifteen complete maximum-independent-set domains on original Vega support 24542

For each of the fifteen maximum independent sets below, every nonnegative physical capacity of total one for which that set has maximum mass has a feasible half of unordered edge energy at most 1/50. The statement includes ties and vanishing site capacities by the perturbation and compactness argument in [the original owner proof](Thirteen-complete-owner-domains.md).

| Maximum independent physical sites | Closed exceptional systems |
|---|---:|
| {1, 2, 3, 10} | 6 |
| {2, 3, 4, 10} | 6 |
| {3, 4, 8, 11} | 6 |
| {4, 6, 8, 11} | 14 |
| {6, 7, 8, 11} | 4 |
| {1, 2, 9, 12} | 6 |
| {1, 7, 9, 12} | 14 |
| {6, 7, 9, 12} | 4 |
| {8, 10, 12} | 3 |
| {1, 2, 3, 14} | 15 |
| {2, 3, 4, 14} | 15 |
| {1, 2, 9, 14} | 9 |
| {1, 7, 9, 14} | 9 |
| {3, 4, 11, 14} | 9 |
| {4, 6, 11, 14} | 9 |

The [exact coverage index](coverage-86.json) reconstructs 86 of the 94 representative cases and 166 of the 179 physical cases. The complete certificates have 867 physical regions, 5,260 positive policy terms and 18,764,078 polarized controls. Individual verified checkpoints 8, 72 and 88 added 51, 118 and 145 regions respectively, covering six original physical systems. The eight representative indices still outside this index are 7, 10, 12, 45, 47, 85, 87 and 90.

The [aggregate verifier](replay_all_24542.mjs) rebuilds the strict decision forest and the physical automorphisms, reconstructs every covered cone from the original signed rows, checks its physical half tables, and prevents counting the same cone twice. The snapshot immediately before the last three certificates also passed a complete independent local Node replay across 83 representatives and 15,327,226 coefficients.
