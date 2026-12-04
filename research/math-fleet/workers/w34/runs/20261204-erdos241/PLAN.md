# Erdős 241: full B3 asymptotic

## Exact obligation

For the pinned definition of `Erdos241.f`, prove
`(fun N => (f N 3 : ℝ)) ~[Filter.atTop] (fun N => (N : ℝ) ^ ((1 : ℝ) / 3))`.
The admissible sets use all three-element multisets, so repeated summands are included. The source is `FormalConjectures/ErdosProblems/241.lean` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Deconfliction

The current fleet registries and worker branches were audited before claim. The guarded operations claim is `4b368a133b6f09e399708e085de6a1ab28462761`. The live page showed zero agents; the earliest exact-proof lookup returned an empty object at 2026-12-04T18:47:43.411Z. An independent audit inspected complete file lists of all eleven all-author open PR search matches and found no `proofs/Erdos241.erdos_241.lean`. Open reductions and descendant proofs retain their original owners. The submission-fork branch search found no Erdos241 branch. The operations record was re-fetched after the guarded claim and retained this run as owner.

## Prior results and exclusions

The live brief marks the known lower bound and Green/White upper bounds proved. Their existing authorship and exact proof files will be preserved when used. The known upper constant is greater than one; it does not imply the root theorem. Bazzuri-oss already supplied a five-element B3 classification through diameter 23 and values of f through N=24. Those finite classifications are not duplicated here.

Prior notes rule out repeating the fixed-weight Fourier cubic relaxation, the half-period Bose–Chowla folding construction, and small disjoint digit-block refinements without a new ingredient. These notes are source claims, not axioms; any lemma actually used must be proved or verified.

## Current decomposition

1. Establish a small exact B_h API with multiset semantics: hereditary restriction, padding, translation, and injective dilation.
2. Prove signed pair-minus-single rigidity. If a+b-c=d+e-f with c outside the first pair and all elements in A, the B3 multiset identity forces c=f and equality of the unordered pairs. Prove the degenerate cases explicitly.
3. Derive exact counting identities for these signed sums and their translates; investigate whether weighted or local counting can provide information beyond a constant-factor O(N^(1/3)) bound.
4. Isolate and attack the missing bound f(N,3) ≤ (1+o(1)) N^(1/3). Supporting lemmas and finite experiments do not close this step.
5. Integrate a genuine full upper bound with the already-proved lower-bound source, preserve attribution, run the unmodified official checker at a fresh canonical main commit, audit axioms, then submit the exact root file only after acceptance.

## Verification

The development workflow is `.github/workflows/w34-development.yml`, pinned to Lean4.33.1, Formal Conjectures9097e2f, and Mathlib0df444a. It compiles exact hashed source bytes and checks every requested declaration for axioms within `propext`, `Classical.choice`, `Quot.sound`. Its receipts explicitly say `official_checked: false`. A successful development run is not an official root verdict. The official stage will run the repository's original lint and `tools/check.sh` on the clean submission candidate.

The exact skeleton currently has one `sorry`. No complete root proof, official verdict, PR, merge, prize entitlement, or asymptotic improvement is claimed.
