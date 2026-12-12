# Full D1 donor certificate

Session: `sess-20261211-2255-82f0`.

Status at this source checkpoint: the complete rational certificate and the generated source archive are independently checked. The two full-threshold sample leaves are Lean accepted. Verification of all 1,694 generated leaves and the complete assembly is still pending. The registered 16-vertex theorem and the full Erdős 128 conjecture are separate obligations.

## Exact mathematical scope

The donor has original labels 1 through 12 and 14, with the 28 undirected edges fixed in `Compact.Domain`. Its distinguished heavy set is {1,2,3,4,5,6,7,9}. For nonnegative weights of total mass one, every independent set has mass at most 2/5 and the distinguished set has mass at least 1/2. The certificate constructs dominated nonnegative weights of mass 1/2 and **ordered** edge energy at most 1/25. Each undirected edge contributes twice to that ordered energy.

The actual core theorem is homogeneous. For total mass M, it proves the same conclusion with half mass M/2 and energy bound M²/25. It uses the twenty fixed independent-set inequalities and the heavy-set inequality. The accepted original-domain bridge supplies those inequalities from the universal independent-set assumption, deletes the original zero coordinate, and inserts it again in the final half weighting. The original `ImageRegion 3` interface has a strict heavy inequality; the homogeneous core also covers equality. See [Domain.lean](../../../../lemmas/E128Session82f0/Compact/Domain.lean).

## Why one checked leaf gives a genuine half

Let s be the exact linear system at one leaf. Its rows include the twenty independent-set bounds, the heavy-set bound, and exactly the signed ancestor conditions for that leaf. All inequalities are scaled by 40. The corresponding nonnegative linear forms are:

| Condition | Nonnegative form |
| --- | --- |
| Coordinate weight | 40 wᵢ |
| Independent set I | 16 M − 40 mass(I) |
| Heavy set H | 40 mass(H) − 20 M |
| Greater side of split S | 40 mass(S) − 20 M |
| Lesser side of split S | 20 M − 40 mass(S) |

A candidate half is described by a set T and a pivot p outside T. It keeps every weight on T, gives p the remaining mass M/2 − mass(T), and sets the other coordinates to zero. Two exact capacity certificates prove

`mass(T) ≤ M/2 ≤ mass(T) + wₚ`.

These inequalities imply coordinatewise domination and exact half mass. Each capacity certificate consists of a positive integer denominator, an unrestricted signed mass coefficient, and nonnegative integer multipliers of the actual linear-system rows. Its coordinatewise coefficient comparison and its scalar bound comparison are checked using integer arithmetic. The nonnegative multipliers preserve the inequality directions. See [Capacity.lean](../../../../lemmas/E128Session82f0/Compact/Capacity.lean) and [Half.lean](../../../../lemmas/E128Session82f0/Compact/Half.lean).

The energy check uses a positive common denominator D and positive candidate-half weights hⱼ with sum D. Write Fₐ for a nonnegative facet form, cₖ for an unrestricted square normal, and Eⱼ for the ordered energy of candidate half j. The stored integer matrix is arranged so that its quadratic evaluation is

`3200 D M² − 50 Σ pₐᵦ Fₐ Fᵦ − 80000 Σ qₖ (cₖ · w)² − 80000 Σ hⱼ Eⱼ`.

All product weights pₐᵦ and square weights qₖ are nonnegative integers. Every entry of the residual matrix is independently checked to be nonnegative, so its quadratic evaluation on a nonnegative weight vector is nonnegative. The product and square terms are also nonnegative. Consequently

`Σ hⱼ Eⱼ ≤ D M²/25`.

Since the positive half weights sum to D, at least one candidate half has energy at most M²/25. Squares are used only through their universal nonnegativity; their normals are never introduced as linear hypotheses. The soundness theorem is ordinary Lean mathematics, and each concrete leaf supplies its closed integer check. See [Certificate.lean](../../../../lemmas/E128Session82f0/Compact/Certificate.lean).

## Discharging every branch

The complete baseline packet has 1,694 leaves, 1,693 binary splits, and depth at most 31. Every split compares a fixed set mass with M/2. The real linear order proves that either its greater side or its lesser side holds. `FullExplicit.Assemble.split_sound` combines the two child theorems and retains only their common parent system. It is the same ordinary split argument as the accepted generic tree-soundness theorem.

The generated assembly applies that rule once to every original split. There are 55 disjoint subtree modules containing at most 64 leaves each, followed by a top assembly with 54 remaining splits. Each node theorem states only the half-weight conclusion under its exact signed path system. Its proof uses the already checked child theorem constants, avoiding repeated expansion of certificate payloads during assembly. No branch assumption remains in the final core theorem. The final donor theorem is `E128Session82f0.FullExplicit.Baseline.Assembly.donor`.

The generated archive contains 1,750 modules and 18,967,957 UTF-8 source bytes. Its shared dependencies and the final four-row interface are separately pinned. The exact tar/gzip archive has SHA256 `92dd5c7a7e3163b1038fcecc20199105233b0be592fdcb71f2ce33f6e9acb5e6`. Every archive member has a path, byte count, SHA256 and Git blob hash. The independent [source and coverage review](compact-checker/full-explicit-archive-review-03.json) checks every leaf path/table and every branch connection, in addition to byte bindings. These are source checks; complete Lean acceptance still requires every strict compiler, fresh kernel, literal-contract and axiom gate.

## Original support-map interface

After the donor theorem passes its complete gate, `Baseline.Result.alternateHeavyRow` supplies it to the already accepted `FullTransfer.alternateHeavyRow_of_sparse`. This gives exactly original support-map rows 2, 3, 5 and 6 under their original nonnegativity, mass, strict 2/5 independence, heavy-core and support assumptions. The new result has no extra donor or pushforward-bound premise. Other rows and the registered heavy-core assembly remain separate work.

The original donor graph, maps, support lift, rounding argument and earlier certificate research retain W9061604/W160/W17/@AmfixXx/@sanchan credit. W9061605 retains registered 16-vertex integration ownership. A modular donor proof does not itself establish compliance with the upstream single-file size/compile limits or prove the registered ancestor.
