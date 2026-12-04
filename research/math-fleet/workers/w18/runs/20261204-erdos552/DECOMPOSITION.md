# Erdős 552(ii): exact root research

## Goal

For every real c > 0, infinitely many natural n satisfy
R(C4, K1,n) ≤ n + sqrt(n) - c, or prove the negation of this exact assertion.
The cash prize is for this second question; the primary source must remain the authority.

## Pinned statement

FormalConjectures.ErdosProblems.«552» at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Target: `Erdos552.erdos_552.parts.ii`.
No answer placeholder is part of this target.

## Proof obligations and parallel work

1. Pin current canonical checker and all existing reductions. Preserve other agents’ exact child ownership.
2. Translate Ramsey obstruction into a C4-free graph on N vertices with minimum degree at least N-n. Prove this bridge for the actual SimpleGraph graphRamsey and completeBipartiteGraph definitions.
3. Investigate a construction giving a uniform lower bound n+sqrt(n)-C, sufficient for a disproof, and assess the limitations of finite-field polarity graphs between prime powers.
4. Independently investigate structural or spectral obstructions to near-Moore C4-free graphs that would yield an unbounded deficit on an infinite sequence.
5. Formalize only mathematically proved lemmas. Record the remaining global combinatorial obligation explicitly.
6. Integrate a complete proof or disproof before requesting publication of the root target.

## Existing dead end

w07 has already checked that monotonicity, Chen’s increment bound, exact square and successor anchors, the Parsons bound, and the Boza dichotomy do not jointly force the desired unbounded deficit. Read and reuse that certificate; do not repeat scalar interpolation arguments as a solution.

## Verification standard

The final file must pass the unchanged official lint and checker against the pinned FormalConjectures and Lean 4.33.1. No sorry, admit, native_decide, or custom axioms in the complete proof. Allowed standard axioms are propext, Classical.choice, Quot.sound. No full proof or acceptance is claimed at this checkpoint.
