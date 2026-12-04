# A308734 full-target research plan

Claim: completion-support-3dc47d81-20261204, worker w25, 2026-12-04T06:25:57Z.

## Exact obligation
For every natural n > 1, produce natural a,b,c,d,x,y with
n = (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2.
The target is type_of% @OeisA308734.conjecture at the pinned Formal Conjectures commit. No hypothesis may be added and the permitted prime supports must remain {2,3} and {2,5}.

## Existing work and boundary
The accepted R1 reduction has two hypotheses; H1 is proved through the sum-of-two-squares criterion. H2 still excludes an obstruction for every candidate smooth-square pair when 4 does not divide n. The known computation to 1.6e11 is not an all-n theorem. Banerjee's almost-prime relaxations are inputs to assess, not proofs of the required smoothness.

## Independent lanes
1. Arithmetic structure: inspect the precise R1.H2 quantifiers, scaling/descent, quadratic-form identities, and possible uniform covering arguments.
2. Obstruction search: seek exact modular obstructions or a finite covering certificate; any computational search has explicit bounds and cannot imply the full positive theorem.
3. Formal infrastructure and independent challenge: develop an exact reusable witness checker and useful scaling lemmas, inspect assumptions and possible false inferences, and prepare the pinned Lean check.
The root integrates claims and evidence, preserves original authorship, and owns all publication.

## First milestone
Save exact upstream source and starter proof, recover the current reduction and prior notes, and turn each candidate route into a precise mathematical obligation or a documented counterexample. Mathematical work begins only after the worker claim and shared-registry conflict checks.

## Completion standard
No sorry/admit/custom axiom in the submitted file; exact signature and source comparison; official lint and checker on a clean current-upstream branch; exact hashes and raw successful receipt; independent review of those bytes; upstream PR and actual merge readback. Until then, the full problem remains open.
