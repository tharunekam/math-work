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
