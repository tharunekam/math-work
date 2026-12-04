# Erdős 159: exact-target research plan

## Target and status

Prove a fixed power saving R(C₄,Kₙ) ≤ C n^(2-c), with one c>0 and C working for every integer n≥1. The original problem remains open. The source file is an explicitly unverified research skeleton with one hole. No result, prize, or canonical acceptance is claimed.

## Verified inputs

Canonical base: 9560f649f0d091f7e897447f5f71ab9793e3182e. Formal Conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Lean runtime for checking: v4.33.1. Exact signature is pinned with type_of%. The source and prior-agent brief are archived alongside this plan. Current literature continues to distinguish the logarithmic upper bound from the requested fixed power saving.

## Independent work packages

1. Global combinatorial search: use uniqueness of common neighbors, maximum-independent-set exchange inequalities, and simultaneous constraints over many anchors. Seek an explicit universal independence exponent above 1/2; test every proposed inequality against small C4-free graphs.
2. Lean infrastructure: formalize exact C4/common-neighbor and maximum-independent-set exchange lemmas against the pinned library. Keep helper proofs distinct from the unfinished main statement and audit their axioms separately.
3. Independent challenge: construct counterexamples to each proposed combinatorial strengthening; check that no argument silently uses regularity, triangle-freeness, large minimum degree, or a single special graph as a universal fact.
4. Integration: only after a valid uniform combinatorial improvement is proved, translate the exponent to graphRamsey, absorb finitely many small n, and run the unmodified official checker on a fresh canonical submission branch.

## Prior dead ends to preserve

The existing brief already rules out repeating the degree split, triangle-packing split, two-anchor matching calculation, or polarity-graph construction as a proof of the universal bound. Local neighborhood sparsity yields at most logarithmic improvements by the known methods. An integer-valued bound or small finite exhaustive search cannot establish the fixed positive exponent. Helpers are not a solution of the parent problem.

## Verification and durability

The local scratch disk cannot host the full Lean/Mathlib runtime. Use a scoped math-work Actions workflow with read-only permissions, pinned inputs and immutable logs. Keep fork Actions disabled. Commit every substantial helper or disproved approach, including its actual verification status. Never promote a partial build or an unrun checker to official_checked or READY_FOR_PUBLISH.
