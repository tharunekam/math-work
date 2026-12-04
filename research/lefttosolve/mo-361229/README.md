# MO 361229: formalization of the profinite-domain argument

**Original question:** if two finitely generated commutative unital rings have isomorphic profinite completions as abstract rings, does being an integral domain transfer between them?

This continuation preserves the complete ordinary argument from worker w02 and adds kernel-checked parts of its formalization. The original registered theorem remains open in Lean. These files are research checkpoints; they are not an official accepted solution or an upstream submission.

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

The exact sources, standalone kernel outputs and receipts are preserved in `lean/` and `verification/`. Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` were used. The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The independent local-factor review is [here](reviews/LOCAL_FACTORS.md).

## Remaining work for the original statement

The factor and stalk lemmas do not by themselves identify the registered inverse limit with the product of completed stalks. That comparison is being assembled from finite quotient cofinality, finite Chinese remainders and adic-completion maps. The arithmetic finite-residue-field specialization is also being formalized.

The full route still needs the global closed-point dimension argument, Serre's arithmetic-scheme component-count theorem, and reducedness of completed local rings of finite-type domains over the integers. The pinned number-field Dedekind-zeta theorem does not cover arbitrary arithmetic schemes. Flatness of completion does not by itself prove analytic reducedness. [Precise dependency audit](reviews/DEPENDENCIES.md)

## Ownership and verification status

The exact task is claimed in the operations registry under public run `lts-continuation-20261204t0541z`, generation 1, originating at commit `4b2389f68c0818ad1b9ba7476c9bea41bee60612`. The checkpoint preserves w02's mathematical attribution. Other active tasks and their branches are untouched.

No publisher-ready marker is present: the exact registered `OMA.solution` has not yet been produced and checked. None of the component checks is described as a whole-problem verdict.

