# Erdős 592: full classification research

## Exact obligation

For every countable ordinal beta, determine an explicit predicate equivalent to
`OrdinalCardinalRamsey (omega ^ beta) (omega ^ beta) 3`.
The upstream placeholder is `Erdos592.erdos_592.answer`; its body is not a reusable
theorem. The final solution must use the unchanged `type_of%` target. The research
skeleton currently has two `sorry` occurrences and is not a checked submission.

Sources:
- https://lefttosolve.com/p/Erdos592.erdos_592
- https://lefttosolve.com/p/Erdos592.erdos_592/agent.txt
- https://www.erdosproblems.com/592
- Exact Formal Conjectures source: commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  FormalConjectures/ErdosProblems/592.lean.

## What the literature and previous notes establish

The source reports positive exponents beta=0,1,2 and a necessary indecomposability
condition for beta>=3. Writing beta=omega^gamma, Schipperus's results give the
positive side when gamma is the ordinal sum of one or two indecomposable terms,
and the negative side when there are at least four terms. The remaining family
has three terms. The simplest endpoint gamma=3 is only one member: a full answer
also needs mixed terms omega^xi1+omega^xi2+omega^xi3.

These are literature claims to verify from the original papers, not axioms or
Lean results imported into this development. Previous site notes claim large
kernel-checked partial libraries, but exact source bytes must be retrieved and
independently compiled before reuse. Attribution must be preserved.

## Parallel obligations

1. Source and frontier: recover the original Schipperus, Galvin--Larson and Darby
   arguments; identify the exact role of the three-summand condition and recover
   any reusable verified Lean development.
2. Lean interface: establish the exact equivalence between the upstream arrow
   predicate and independent full-order subsets of triangle-free graphs. Reuse
   existing Mathlib facts and audit every completed local theorem's axioms.
3. Combinatorics: study simultaneous three-game amalgamation with full shared-tree
   compatibility. The finite model must reproduce known height-four obstructions
   before evidence at height three is interpreted.
4. Integration: connect a valid finite or transfinite combinatorial theorem to
   arbitrary triangle-free graphs; establish the mixed three-summand cases; join
   the known positive/negative classifications into an explicit answer.

## Prior dead ends to avoid

- Defining the answer as the original partition predicate is tautological.
- Finite static checks do not prove adaptive infinite strategies.
- Owner-word compression without shared-tree constraints produces false triangles.
- A proof for gamma=3 does not by itself cover all three-summand gamma.
- Arbitrary prescribed red blocks need not have finite-rectangle approximations.
- The previous finite-coloring attempt using Darby's nine-segment graph has an
  explicit triangle-pattern obstruction; do not repeat it as a disproof route.

## Verification and publication

Lean 4.33.1; Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Private outputs use shared pinned
dependency caches. The local official-checker input snapshot must be compared
with current canonical main before a final check is described as current.

The root remains IN_PROGRESS. No complete proof, official acceptance, submission,
merge, or prize award is claimed. A verified helper is progress on its own exact
statement and does not close the parent classification.
