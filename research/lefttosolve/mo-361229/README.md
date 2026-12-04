# MO 361229: formalization of the profinite-domain argument

**Original question:** if two finitely generated commutative unital rings have isomorphic profinite completions as abstract rings, does being an integral domain transfer between them?

This continuation preserves the complete ordinary argument from worker w02 and adds kernel-checked parts of its formalization. The registered completion has now been identified with the full product of completed local rings, under the original finite-type hypotheses. An abstract isomorphism of the registered completions now gives an actual bijection of closed points, ring isomorphisms of their completed stalks, residue-field isomorphisms, and equality of the finite number of closed points of each norm.

The original registered domain-transfer theorem remains open in Lean. These files are research checkpoints; they are not an official accepted solution or an upstream submission.

## Mathematical provenance

The ordinary argument follows Laurent Moret-Bailly's suggestion to use arithmetic zeta functions. It reconstructs completed local rings, their residue fields and dimensions, proves equidimensionality, uses Serre's pole-order theorem to count ordinary irreducible components, and descends reducedness. The original question, local-factor observation, 2020 suggestion and Jaikin-Zapirain's related 2023 work retain their attribution.

- [Original question](https://mathoverflow.net/questions/361229/finitely-generated-commutative-rings-with-the-same-profinite-completion)
- [Original w02 checkpoint](https://github.com/tharunekam/math-work/tree/9cfa3f4cbc42e8423093957b7e927deb4cb5cafb/research/math-fleet/workers/w02)
- [Preserved written proof](sources/proof.md), [source audit](sources/source-audit.md), and [ordinary-proof review](sources/independent-review.md)
- [Registered statement](sources/statement.lean), unchanged at canonical upstream commit `bfea716eb2a6808ab6c3382a016dde96352682da`; Git blob `0ec1853d52ffe5390d61cb3945f2c1a89d3907ef`

This is continuation of an existing public argument, not a new discovery claim for this date.

## Checked Lean contributions

1. `LocalFactors.lean` identifies primitive nonzero idempotents of arbitrary products of commutative local rings with coordinate indicators. An abstract product-ring isomorphism induces an actual bijection of index sets and an actual ring isomorphism of each pair of matched factors, intertwining coordinate evaluation. Infinite and empty index types are included.
2. `FactorInvariants.lean` preserves the actual residue fields, their cardinalities, and the Krull dimensions of these matched factors.
3. `ClosedLocalCompletions.lean` proves that every Noetherian ring embeds in the product of its completed local rings at closed points. Reducedness descends through this map and through an abstract isomorphism of the products. A reduced ring with irreducible prime spectrum is a domain.
4. `CanonicalDefinitions.lean` copies the exact registered definitions of `FinIdeal` and `profCompl`, using focused imports. Its definition bodies are unchanged.
5. `FiniteCompletion.lean` constructs the canonical completion map, identifies the completion of any finite ring with that ring, and proves the domain-transfer conclusion when both input rings are finite.
6. `current/FiniteResidueFields.lean` proves that the integers form a Jacobson ring and that every field of finite type over the integers is finite. It applies this to every closed residue field, respecting the canonical integer algebra on the quotient.
7. `current/CompletionDecompositionCore.lean` constructs the full registered completion isomorphism with the product of completed local rings. Its proof uses finite-quotient cofinality, a finite Chinese-remainder argument and compactness of finite compatible choices. The registered declaration block is byte-identical, with SHA-256 `cdacc1dbcfb4d1bf0ba923ca1e94b99094d69210db50a636e9d614b47c8655bc`.
8. `current/FiniteTypeEquivalence.lean` specializes that result using only the original finite-type integer-algebra assumption. `current/ClosedPointFactors.lean` supplies the previously proved primitive-idempotent reconstruction in the current module format.
9. `current/PointsOfNorm.lean` proves finiteness of the closed points of each residue-field cardinality. `current/ClosedPointMatching.lean` and `current/FiniteTypeDecomposition.lean` recover actual closed-point and residue-field bijections, and then prove equality of every closed-point count, directly from the registered completion isomorphism.

The exact sources, standalone kernel outputs and receipts are preserved in `lean/` and `verification/`. Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` were used. The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The independent local-factor review is [here](reviews/LOCAL_FACTORS.md).

## Remaining work for the original statement

The comparison with the registered inverse limit and the arithmetic finite-residue-field input are now proved. The full route still needs the local and global dimension comparisons, the arithmetic-scheme zeta component-count theorem, and reducedness transfer in full mixed-characteristic generality. Additional formal work on the finite-source case, positive-characteristic reducedness and integer torsion-freeness is in progress and will receive a separate exact checkpoint.

The pinned number-field Dedekind-zeta theorem does not cover arbitrary arithmetic schemes. Flatness of completion does not by itself prove analytic reducedness. The earlier [dependency audit](reviews/DEPENDENCIES.md) records the original gaps; the completion and closed-point reconstruction gaps have been closed by this checkpoint.

## Reproducible module structure

The files in `lean/current/` use Lean 4.33's public module system. Compile `FiniteResidueFields`, `CompletionDecompositionCore`, `ClosedPointFactors` and `PointsOfNorm` first, then `FiniteTypeEquivalence`, `ClosedPointMatching` and `FiniteTypeDecomposition`. Add that module directory and the pinned Mathlib package build directories to `LEAN_PATH`. The current graph contains the exact registered declarations only once, in `CompletionDecompositionCore`.

The earlier standalone files in `lean/` and the source inputs in `lean/decomposition-inputs/` retain their original bytes for provenance. They are not additional imports of the current graph. Their legacy module headers can trigger substantially larger transitive library loads in Lean 4.33. All checks used the shared runtime lock and wrote only project-owned compiler outputs; no Mathlib or toolchain rebuild was used.

The current check receipts, source hashes, raw outputs, input manifests and dependency hashes are in `verification/current/`. The original receipts remain preserved. Only exit-zero source bytes are included as checked contributions.

## Ownership and verification status

The exact task is claimed in the operations registry under public run `lts-continuation-20261204t0541z`, generation 1, originating at commit `4b2389f68c0818ad1b9ba7476c9bea41bee60612`. The checkpoint preserves w02's mathematical attribution. Other active tasks and their branches are untouched.

No publisher-ready marker is present: the exact registered `OMA.solution` has not yet been produced and checked. None of the component checks is described as a whole-problem verdict.

