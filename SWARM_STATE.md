# OeisA308734.conjecture

Problem [Sun’s restricted four-square conjecture](https://lefttosolve.com/p/OeisA308734.conjecture). Status IN_PROGRESS. Fleet owner W105, generation 16, [atomic claim](https://github.com/tharunekam/math-work/commit/92c581cc9ab23c56062f2b62a7d64402e4010333). Shared branch created from the last verified W105 checkpoint.

| Lemma or obligation | Status | Scope |
|---|---|---|
| primitive_selector_delay | CLAIMED(sess-20261208-0415-540d, 2026-12-08 04:15 UTC) | Construct positive seven-mod-eight inputs with a provably large minimal second exponent on the selected branch. |
| primitive_finite_certificate | PROVED(sess-20261208-0415-540d) | Prove a concrete exact witness and the first-root exclusions in pinned Lean and replay independently. |
| primitive_alternative_root | CLAIMED(sess-20261208-0415-540d, 2026-12-08 04:15 UTC) | Give an admissible alternative first root when arbitrarily many selected-branch exponents fail. |
| pointwise_representability | CLAIMED(sess-20261208-0427-1c15, 2026-12-08 04:30 UTC) | For every n > 1, produce an admissible representation, or exhibit a certified counterexample. |

The upstream target remains outstanding. The three research lemmas have no admitted declarations. The main assembly has one mathematical obligation outstanding. The previous finite, local and selection results and dead ends are in [W105 STATE.json](https://github.com/tharunekam/math-work/blob/22ba9b55f4c3bd4c92f6f13f2fe751698b636e6d/research/math-fleet/workers/w105/STATE.json).

### Primitive first-root obstruction

sess-20261208-0415-540d completed and independently reviewed the paper proof in `research/primitive-selector/whole-branch.md`. For every maximal depth k≥1 it constructs represented n≡7 mod 8 for which the selector chooses 1 and no representation has first root 1. The alternative first and second roots are 3 and 1. The finite depth-two input and its generator are archived. Lean verification of the full finite instance and formalization of the general reasoning are separate obligations.

### Verified primitive examples and supporting lemmas

The 239-digit depth-two certificate excludes every first-root-one representation and supplies an alternative with restricted roots 3 and 1. For the separate depth-one input 3,531,713,351, first root 1 works and the smallest permitted second exponent is exactly 5. Both proofs quantify over all natural free coordinates. [Depth two](https://github.com/tharunekam/math-work/blob/a6f000d6083c03b452465f3d05850e16705f3e60/lemmas/PrimitiveFinite.lean) · [Depth one](https://github.com/tharunekam/math-work/blob/a59d38fd7595ae09f001b7d8cfcd97a4eaca5ee9/lemmas/PrimitiveFiniteDelay.lean)

Kernel replay covers the local norm lift, the valuation step on a prime-chain edge, and the modulus-nine seeds and chain bound. Their source digests and commands are in [the four-module receipt](https://github.com/tharunekam/math-work/blob/7f4336f706b3ecf8065c4db7a9b851b3ff6b209b/verification/primitive-selector/four-modules.json). The [positive-delay paper](https://github.com/tharunekam/math-work/blob/f49e8d0ec4f18a5dc6353548073bfd856ab47929/research/primitive-selector/positive-delay.md) proves unbounded growth of the least second exponent on examples where the selected first root succeeds.
