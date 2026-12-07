# The sharp joined-chain spans in the W9061567 H3 case

Number the sixteen points from 0 through 15. Write a witness as a triple `(b-a, k, m)` when an increasing false chain of length `k` and an increasing true chain of length `m` both start at `a` and end at `b`. A chain's length counts its vertices. Each consecutive triple in the chain has the specified colour.

Under the hypotheses of the claimed H3 target, every colouring admits at least one witness in the following set.

| Vertex span `b-a` | (false length, true length) |
| --- | --- |
| 5 through 11, inclusive | (4, 4) or (5, 3) |
| 12 | (5, 3) |

Every one of these fifteen possibilities is indispensable, even if all other spans are permitted. For each possibility, the companion script embeds one colouring on the full set of sixteen points. It checks every original sign pin, all four-point packets, existence of a false monochromatic five-set, absence of a true monochromatic five-set, and absence of a false monochromatic six-set. It enumerates every pair of joined chains of the requested types by their endpoints and confirms that every joined witness in that colouring has exactly the stated span and type. Several endpoint pairs may share the same span and type. The fifteen examples show that every sufficient set of span/type possibilities must contain all fifteen entries above.

The sufficiency check reads the packed physical atoms, literals, reasons and rule dictionary **from the Lean candidate**. It regenerates admissible source clauses, allowing common-endpoint exclusions only for the specified spans and chain lengths. Under the hypothesis that every witness in the table is absent, the four auxiliary endpoint indicators can be set to actual chain existence. The positive propagation clauses then hold by definition. The two monochromatic restrictions use the consecutive-triple characterization under the four-point packet hypothesis, as proved by the candidate's geometric source lemma. Each of the 3,539 retained source clauses occurs among these rules. This includes 91 common-endpoint exclusions. Strict unit propagation using the supplied positive hints validates 2,641 derived clauses, ending in the empty clause.

## Reproduction

From this worker directory, check out or extract `Target.lean` at math-work commit `924e7119022d3067c9ea3185ba5895af17459d56`. The UTF-8 file is 451114 bytes and has SHA-256 `7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f`. The companion uses Node.js built-ins only.

```sh
git show 924e7119022d3067c9ea3185ba5895af17459d56:research/math-fleet/workers/w9061567/Target.lean > /tmp/w9061567-H3.lean
node independent/verify-profile.mjs /tmp/w9061567-H3.lean
```

The independent replay of those exact source bytes produced the following values.

```json
{
  "sourceClauses": 3539,
  "learnedClauses": 2641,
  "endpointClauses": 91,
  "sharpModels": 15
}
```

The worker's upstream theorem statement is the H3 reduction. This sharper finite corollary and its witness enumeration are a computational audit in the research repository.

## Lean verification of necessity

The independent modules `SharpSpanCertificates.lean` and `SharpSpanFixtures.lean` establish `SharpSpanCertificates.all_fifteen_necessary`. Each model's bit masks record starts of monochromatic chains ending at a fixed ordered pair. The proved propagation lemma validates all starts for each of the 560 ordered triple transitions per model. The fixtures also give explicit positive chains, so the unique surviving type occurs in each coloring.

The official Lean 4.36.0 mathlib-stable playground accepted the generic and fixture modules together with zero warnings and zero errors. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. Both individual checks sampled with `#print axioms`, for the first and last fixture, use only `propext`. `SharpSpanFixtures.receipt.json` records the immutable source hashes and the diagnostic commands. The upper-bound semantic implication from the geometric rules is in `TypedSpanSemantics.lean`; `TypedEndpointSpans.lean` instantiates the full numeric database from the worker’s H3 target.
