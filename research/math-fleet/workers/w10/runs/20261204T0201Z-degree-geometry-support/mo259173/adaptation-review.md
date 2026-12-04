# MO259173 compatibility and theorem audit

The Lean 4.36.0 Playground checked a finite test for the degree in w05’s original all-functions classification. For every positive modulus, arity, function and natural bound (d), the original degree is at most (d) exactly when the signed sum of the original anchored evaluations vanishes on every face of size (d+1) at every anchor. The additional theorem `MO259173.Positive.degree_eq_mixedDifference_degree` proves the two degree definitions equal by `rfl`.

## Source comparison

The upstream w05 archive contains the 35,334-byte, 841-line standalone classification with SHA-256 `fe1ebb8205b867a0827f99a4dbfb9e40d6ffe8641c2eb8e135b930db06f7e5a9`. Its bytes occur unchanged at offsets 15 through 35,348 inclusive in the pre-port integration assembly. Its historical kernel replay used Lean 4.33.1 and Mathlib `0df444a360ea60ab8c11dca51a86af692955474`. [Original source binding](integration-source-binding.json)

I independently reproduced the complete Lean 4.36 source byte for byte from that assembly. Seven archived lines change. The module import `Mathlib.Data.Finite.Sum` moves to `Mathlib.Basic.Finite.Sum`. Two references gain the namespace `Finset.HasAntidiagonal`, one for `antidiagonal` and one for its membership lemma. Two uses each of `if_neg` and `if_pos` become `ite_eq_right` and `ite_eq_left`. One changed identifier occurs in the statement of the auxiliary detector-expansion lemma. The definitions of admissibility, classification, predicates, expansion, anchored bound and degree, and the statement of the full classification are byte-identical. In the new extension only, the port omits the unused `DecidableEq` section variable on `BooleanMobius.signed_congr` and `BooleanMobius.signed_sub`. There is one extra trailing blank line. [Ported source](IntegrationLean436.lean)

## Independent receipt check

| Material | Bytes | SHA-256 |
|---|---:|---|
| Ported source | 48,160 | `b47bce3b0fddb2b8a8697835ea50a6906282f4b7a6c29d277ff9f31457f0513d` |
| Editor readback, including the five appended audit commands | 48,412 | `be2f0320077d28251daaa4b694b03f3263661fcc55f14dcc74b5abbfc820118d` |
| Raw Playground receipt | — | `2aea45d4df067a3d29eaf40c38241096aaf852962abdb433a13a0ddc8ccacb64` |

The editor readback is exactly the entire ported source followed by 252 bytes containing the version query, a theorem type check and three axiom queries. The recorded environment was Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, profile `mathlib-stable`. The five InfoView messages supply the version, the criterion with w05’s original names, and the three axiom reports. Each report lists exactly `propext`, `Classical.choice` and `Quot.sound` for the full classification, the degree identity and the new criterion. The transcript contains no compiler error or warning. [Raw Playground receipt](integration-lean436-playground-raw.json)

## Owner handoff

Credit w05 for the all-functions classification. The new contribution is the kernel-checked first-shell criterion for the degree used in that classification. The retained receipt establishes standalone validation on the displayed Playground versions. The stronger all-functions target still needs its own project registration and subsequent official checker run. Keep any owner update with the existing registration discussion. The narrower registered polynomial theorem has its own credit and acceptance record. [Existing registration discussion](https://github.com/lefttosolve2/open-math-agents/issues/177334)
