# Independent root review of the checked maximum principle

Reviewed by `/root`, independently of the formalization author `/root/runtime_audit`, on 2026-12-03.

## Exact artifact

Checked source: `MaximumPrincipleMinimal.lean`.

SHA-256: `ed15b98062bef682f98ed89620af32be8c4991e80f2f112c0375ab2bca325c21`.

Compiler log SHA-256: `e5f8f0f80b7cdeadc39ea503fed809dd17362b01f03f91625a3b30d360ffcab4`.

The root read the successful log and receipt, compared the corrected canonical source against the previously reviewed candidate, and checked the exact copied upstream definition block and auxiliary proof body. The only proof-body correction after the initial source review was adding `Nat.cast_id` to the replicate-sum simplification. The focused import closure also adds the natural-number order instance needed by the final finite-subset argument.

## Mathematical and scope review

The explicit cutoff bounds the score strictly below zero. A finite maximum exists because the score at zero is zero. At a global maximum, appending a positive coin supplies the upper predecessor bound, and maximality supplies the strict integer decrease; uniqueness therefore makes every eligible coin occur in the same optimum. Unbounded shortest lengths push these maxima beyond any prescribed finite set. The submultiset argument then proves equality of finite subsets with equal sums.

The final theorem retains the explicit hypothesis that shortest lengths are unbounded. It also explicitly assumes positivity, the coin 1, unbounded denominations, UniqueSSR, and a chosen family of shortest representations. These hypotheses were not silently derived from the root problem. Zero-total representations are handled through the empty multiset.

The successful full-file run exits 0. Its three printed theorem audits contain only `propext`, `Classical.choice`, and `Quot.sound`; the final theorem has no `sorryAx`. The checked file includes the exact upstream `IsRep` and `UniqueSSR` definitions and does not include or use upstream's unproved `main` theorem. It declares no root `OMA.solution` or `OMA.disproof`.

## Decision

This is a verified auxiliary theorem and can be reused as mathematical infrastructure. It is **not** a proof of mo-489584, an official checker acceptance, a publishable root submission, a new accepted reduction, or an upstream merge. The infinite implication still missing is identified in the research notes. No upstream publication is authorized by this review.

## Explicit shortening extension review

Root inspected the complete new theorem statements and proof bodies, the successful compiler log, and the exact receipt. The extension preserves the previously checked file as a byte-for-byte prefix. The maximum-containment argument places the finite squarefree shortening witness inside a shortest representation, giving a contradiction for every maximizer at or above the stated threshold. Choosing L=n+1 then proves the global bound. All shortening, prefix-bound, positivity, unboundedness and uniqueness assumptions remain explicit. Both new declarations report only propext, Classical.choice and Quot.sound. No exact-root theorem or official root-checker acceptance is present.

Verified extension source SHA256: 31389ff813c95dbf69ac15602cb8f6f1666af449f399dc2b4b0cd9242b977712.
Verified successful log SHA256: 3598ffb92cca3d2e2f3981e2a0bfbf14b5018291de0a1b851cf199f73cd6e0f1.
## Binary application and conditional classification review

The root worker read the complete extensions in BinaryExtraBound.lean and
ConditionalClassification.lean, their successful compiler logs, and exact
receipts. The nested source prefixes preserve all earlier checked bytes.
The binary finset is constructed by ordinary induction and gives an actual
squarefree shortening witness, not a numerical test. The final classification
uses the exact growth condition to establish every power of two, then compares
the binary subset of any coin with its singleton using the checked dissociation
theorem. The bounded/unbounded split is exhaustive by classical logic.

The unbounded-length premise is explicit in the conditional classification.
The dichotomy has no such premise but retains the bounded alternative. Neither
theorem uses the root gap hypothesis to discharge that alternative. All printed
axiom dependencies lie in propext, Classical.choice, Quot.sound; no root theorem,
sorry, new axiom declaration, native_decide, or unsafe proof escape is present.

Verified binary source SHA256:
8075a80d56ebcadb2970693e33ba7a7571802740822c7e11e3c6da4c241d8373.

Verified classification source SHA256:
48aca40c55e2462bba55abd8f5d5af833c264d1ce1ab7e5572e637899b81801e.

Verified classification log SHA256:
268cad42c939b29f6679bd8d2067406111402ea160c58a0f6cd87aa3436d1110.

This independently reviewed kernel result is auxiliary research. Official
root-checker acceptance, a full solution, a new allowed reduction, a submission,
and an upstream merge remain unclaimed.

