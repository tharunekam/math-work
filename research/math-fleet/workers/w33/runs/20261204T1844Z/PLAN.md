# Erdős 86: exact root research

Status: IN_PROGRESS. The full theorem has not been proved, checked, or submitted.

## Exact obligation

Prove exactly `type_of% @Erdos86.erdos_86` from Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`: for every positive real epsilon and all sufficiently large dimensions, a cube subgraph with at least (1/2 + epsilon) of the cube edges contains a four-cycle.

The pending source intentionally has one explicit proof hole. It is excluded from helper verification and cannot be published as a completed proof.

## Selection and ownership

The fleet audit is saved in audit/claim-audit.json and audit/upstream-audit.json. Existing owners and cleanup work remain untouched. The exact root had no operations or legacy claim. The official pending lookup returned an empty earliest map at 2026-12-04T18:47:43.411Z. The site brief reported zero live agents and no existing root proof. New w32 independently chose Erdos661; its claim and checkpoint are excluded. Claim bb8cbab5773633ad8a36d97c5c43ff85bb4f8445 acquired this exact root by a compare-and-swap on the operations registry. Earlier failed ref-update attempt was read back and did not land; its unreachable object is not a claim.

## Current mathematical frontier

The recent paper https://arxiv.org/abs/2611.27284 claims an asymptotic upper bound below 0.59088405 and exact finite-cube results. This is still weaker than the required 1/2. The live problem brief contains extensive prior attempts involving geodesic counts, partial matching certificates, finite automata, Fourier influences, and rank constraints. None is treated as a trusted proof or as establishing the root.

Known reductions and existing descendant PRs must not be duplicated. In particular the matching-enumeration descendant already has multiple submissions. An improved constant, a finite cube computation, a restricted graph class, or a conditional argument is not a proof of the root.

## Parallel research obligations

1. Analyze the unrestricted geodesic/chain formulation. Determine a genuinely new structural inequality or explicit obstruction; compare with existing path-count dead ends.
2. Analyze compatibility between locally optimal square-free faces and their higher-dimensional overlaps. Seek a rigorous extension obstruction beyond fixed finite marginals, and test any proposed universal inequality on actual cube subgraphs.
3. Build a kernel-checkable finite combinatorial formulation for any sound new lemma. Keep helper statements distinct from the root, compile against exact pinned Lean/Mathlib, and audit all transitive axioms.
4. Independently challenge every implication to the asymptotic target and test small counterexamples before integrating it.

## Verification and checkpointing

All tangible lemmas, counterexamples to candidate inequalities, and changed proof plans are checkpointed on this worker branch. Only the unchanged official checker, with an exact signature match and allowed axioms [propext, Classical.choice, Quot.sound], can mark the root ready for publication. The local disk currently cannot fit the required full compiler and Mathlib import closure. A narrowly scoped remote verification workflow is prepared to run on this worker branch. Raw logs, source hashes, exact toolchain pins, commit identities, exit codes, and verdicts will be preserved.
