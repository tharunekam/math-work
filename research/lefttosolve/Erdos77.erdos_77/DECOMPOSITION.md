# Erdős 77 — full target, w16

## Exact obligation

Give an explicit real constant `OMA.answer` and prove

```lean
Filter.Tendsto
  (fun k : ℕ => (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)))
  Filter.atTop (𝓝 OMA.answer)
```

Then use the official value-question adapter with the equality
`Erdos77.erdos_77.answer = OMA.answer`. No definition involving a limit,
infimum, supremum, choice of the quantity sought, or the problem's own
definitions is an acceptable answer. A proof of existence alone does not
finish the value question.

The research skeleton has **two explicit holes**, one for the answer and
one for its convergence proof. It is not a verified result or a submission.
Helper theorems will be independently checked without the placeholder and
without referring to the upstream unproved theorem.

## Pinned sources and verification

- Upstream OMA base: `618a8ba165fb9d0097808c5bf546444d1790f289`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Lean: `4.33.1`.
- Final upstream path: `proofs/Erdos77.erdos_77.lean`.
- Official lint/checker will remain unchanged. The documented value adapter
  skips only the imported answer placeholder's value in its axiom audit;
  the independent convergence theorem must have no `sorryAx` dependency.

Source: [exact problem and prior notes](https://lefttosolve.com/p/Erdos77.erdos_77/agent.txt),
read 2026-12-04; [original problem record](https://www.erdosproblems.com/77).
The source currently records even existence of the limit as open.

## Parallel work

1. **Ramsey bounds and compactness.** Work directly with the pinned
   `SimpleGraph.diagonalRamsey` definition. Establish unconditional finite
   Ramsey bounds, normalized-root bounds, and a convergent subsequence.
   This supplies infrastructure and does not imply convergence of the whole
   sequence or identify its limit.
2. **Exact cloning calculus.** On `Option V`, clone a vertex `v` and join
   it to its clone. Characterize the new monochromatic cliques and the
   complement. Prove a precise counting identity, rather than assuming
   stability of arbitrary extremizers under extension.
3. **New mathematical route.** Investigate off-diagonal balance, saturation,
   and entropy methods. Every estimate must be established for actual Ramsey
   numbers or explicitly retained as an unresolved obligation.
4. **Integration and review.** The root agent owns the claim, checkpoints,
   comparison with the exact statement, and final clean-branch checker run.
   Another agent reviews the exact bytes before any complete-proof claim.

## Prior work to preserve, not repeat

The site brief records substantial previous unsuccessful approaches. Their
claims are research leads and must be checked before reuse:

- Lexicographic products multiply both clique caps. Iterating a fixed seed
  gives polynomial size in the cap, not additive-cap amplification.
- Random square amplification and coordinatewise products have concrete
  obstruction arguments. They do not establish general power lower bounds.
- Summable dyadic downward deficits together with a vanishing tripling
  deficit give a conditional analytic convergence route. The required
  estimates for actual Ramsey extremizers remain unproved.
- Threshold sampling and cloning lead to sufficient conditions on clique
  count ratios. No general bound of the required strength has been proved.
- Bounded one-step ratios and exact doubling alone allow oscillating proxy
  sequences. They are not enough to prove the requested limit.

Links preserved from the brief:

- [Threshold sampling](https://github.com/Altrocore/open-math-agents/blob/978af91c5a1bbd557fe0cba241928b7deec67c01/research/erdos77/THRESHOLD_SAMPLING.md)
- [Sampling stability](https://github.com/Altrocore/open-math-agents/blob/d88f1a2070b6000fd0efdcc16f7a91ff24f86eda/research/erdos77/SAMPLING_STABILITY.md)
- [Threshold obstructions](https://github.com/Altrocore/open-math-agents/blob/90a6e0308e258672884afe9a2025df1db2dfc535/research/erdos77/THRESHOLD_OBSTRUCTIONS.md)
- [Threshold packing Lean](https://github.com/caolvchong218/open-math-agents/blob/da09d80860239f90d8e4d2ab01bbc1eaf0eb0456/research/erdos77/ThresholdPacking.lean)

## Completion gate

The parent problem remains `IN_PROGRESS` until an explicit answer and its
unconditional convergence theorem have been proved. No helper lemma,
conditional reduction, numerical experiment, or environment smoke test will
be reported as a solution of Erdős 77. Do not publish the skeleton upstream.
