# Exact root, arithmetic coverage and publication audit

Independent read-only review on 2026-12-03. The audited local theorem is `MO121687.Full.root_three_obligations`, SHA-256 cc19f8b4226729aa69d3718071fb327fcbd74ffcefd6bb08d56116d63a1eae31. Its assumptions are three mathematical propositions. This audit found no missing dimension, coefficient, or degree case. A successful unconditional guarded submission and merge are separate milestones.

## Original type and inherited proof

The actual 1,351-byte statement from Git object `007c0c6f58b7dec5780920e44b0859e555e7fb6a:statements/mo-121687.lean` has SHA-256 4c08c8ab522b8853726ea140c928a06a012a1dcef055c7c5ae1b18d490e6a63e. Its theorem type matches the intake record and the literal local `R1Reduction.RootStatement`; the extracted type has SHA-256 7b64b61d8e0e46784b8843b3a369102371ce0ad8ddc2157f24741c40a9151e39. The type quantifies over every natural n≥3, takes cumulative sums over i≤k, and compares every coefficient of the exact rational polynomial, including the factor 1/2 in each of the n product terms.

The checker script `dev/audit-root-split.py` compared the entire body of the historical R1, including its rectangular and rounded propositions, three-variable polynomial, positive scaling, and proof of the main implication, byte for byte after isolating the replacement header and target type. It found equality. At n=3 the proof expands the original numerator, then scales by 1/648. At n≥4 the expansion picks a subset S from the product; the full subset contributes the same term as the empty subset. The proof invokes the checked rectangular H1 on the cumulative x variables and H2 on the ordered chain A_i=x_i^n. The reduction does not assume the original target. The final official proof still needs the checker-generated guard on `type_of% @OMA.S_mo_121687.main`.

## Transitive coverage

| Inputs | Local proof or explicit remaining premise |
|---|---|
| n=3 | Original three-variable expansion in R1 |
| n=4 | `four_endpoint` proves the full four-level rounded inequality. The separate three-level terminal follows by setting the fourth increment to zero |
| 5≤n<40 | Top-group averaging stops with two exterior coordinates, so the merge premises only require exterior size e≥2. `ThreeEndpoints` covers every n from 5 to 39 |
| n≥40 | All top groups may merge down to the diagonal, including e=0 or 1. The diagonal identity supplies the terminal value |
| q=1 | Finite Bernoulli comparison for every supported degree, including degenerate atom weights |
| q=0, g≥40 | `large_qZero_cert` |
| q=0, 2≤g<40, 31(n−1)≤34(s−1) | `dense_zero_certificate`, including equality |
| q=0, remaining middle degrees, n≤228 | Moderate inequality covers g≥15,n≥40 when (n+2)g^(2g)≤8n(g−1)^(2g). Otherwise `FiniteMiddleGrids` accepts exactly the needed parameters |
| q=0, middle, n≥229 | `infinite_moderate_qZero` for g≥15. The third local premise gives 2≤g<15, and the separately checked `infinite_middle_certificate` proves all g≥2 directly |

Here q=floor(2(n−1−s)/n) with 0≤s<n. Thus q≤1. In the q=0 branch, Euclidean division gives b=2n−2−2s<n, hence n≤2s+1. The change of coefficient indexing from e+g=n to e=n−g is exact. The finite bound is the strict complement of the closed moderate bound when its two size preconditions hold. There is no cutoff gap at 39/40, 228/229, 14/15 or 39/40 in g. The final finite hypothesis retains all universal degrees and upper subsets through `ComponentCertificate`.

For a two-premise in-memory theorem, reuse `root_from_remaining` and dispatch n≥229 directly using `infinite_middle_certificate`. The existing three-premise formulation can also be used directly. In the hypotheses of `InfiniteSmallGrids`, 2≤g≤14 and 229≤n imply g≤n, so one can set e=n−g, and n≤2s+1 gives baseline zero.

## Publication checks

The unmodified linter accepts an ordinary proof with the required statement import followed only by Mathlib imports, helper definitions, and an exactly guarded `OMA.solution`. It caps this problem's proof at 524,288 bytes. Reductions also have the cap, and must contain only their two to four H definitions and proved helper lemmas. Measures below include all transitive modules exactly once. The stripped measure removes comments, blank lines, imports and diagnostic prints, then adds the union of foreign imports. It excludes the official first import, option repairs, and the final wrapper, so it is an estimate for the intended concatenation.

| Source closure | Modules | Raw bytes | Stripped estimate |
|---|---:|---:|---:|
| RootSplit | 32 | 191,904 | 175,346 |
| RootSplit plus InfiniteMiddle | 49 | 296,550 | 275,314 |
| InfiniteMiddle alone | 36 | 238,514 | 222,670 |
| RootSplit plus InfiniteMiddle and EndpointBridge | 56 | 320,700 | 297,353 |
| Current endpoint numeric sources only, n=5..39, with dependencies | 89 | 524,108 | 505,004 |
| Current finite g=2..14 direct group checks, with dependencies | 35 | 497,664 | 485,102 |
| Current finite coverage glue, without core arithmetic | 55 | 560,497 | 538,539 |

The three- and two-premise root algebraic cores fit the file-size cap. The 75 and 126 helper definitions respectively rule out direct publication of those concatenations as reductions. The source-level declaration scan found no duplicate fully-qualified helper names in either root closure. A concatenated file may still see additional short names, simp lemmas and scopes compared with the original import environment; a fresh compile is necessary. Remove every diagnostic print; replace global options with allowed numeric declaration-local options and import Mathlib in place of the non-approved direct Omega import. The three-premise closure has no global options, while the two-premise union has 8 affected modules. Three-premise standalone logs contain one unused binder in R1 and two stylistic tactic warnings in DenseDouble. The two-premise union adds two stylistic warnings in ComponentBox. Official check.sh diagnoses errors, enforces its 30-minute compile limit and audits the resulting target declaration. Its standard linter warnings do not alone reject a proof.

The sample four-branch fallback at `review/R2RangeReview.lean` preserves the original R1 n=3 proof and its rounding argument. H1 is the genuine rectangular rounding lemma. H2,H3,H4 assert the stronger rounded comparison for arbitrary positive ordered polynomial entries separately on 4..39, 40..228 and n≥229, where the three endpoint/reference regimes differ. The reduction itself is 13,179 bytes and passed the unmodified official lint on the actual Git statement. The generator and its exact lint receipt are included. This is a static architecture demonstration. It has not been compiled or submitted. A step proof should specialize the indexed R1/H2 comparison at its given n; the body of `h2_from_certificates` already branches at fixed n before consuming the appropriate endpoint or all-equal iteration. It need not assume proofs outside the step's range. A reduction can host the four hypotheses; source and time budgets for each concrete leaf still require measurement. If a parent reduction is used, its merged step declarations must be present as official prerequisites. The audited local checkout currently has the original statement but no tracked R1 reduction at that revision.

## Reproduction

`root-split-review.json` records every source hash and import edge's topological order per closure, module-specific options, helper declarations, warnings and name collisions, plus both official-tool hashes. Run `dev/audit-root-split.py` for the source manifest, and `dev/review-fallback.py` for the standalone lint demonstration. Neither performs Lean compilation or changes upstream files. Matching checked structural sources include:

| Module | SHA-256 |
|---|---|
| R1Reduction | f59383c88bb750bf6d069738bf8b9a273a3d2c719f8c3eccb00e217a361e86f9 |
| OriginalReduction | f5556e01ca97c193d2aa96a22b41ddc3d83ab55ff6af2fa678dd503bd74b6c4e |
| H2Assembly | 2a72f5f86e111a9e30ba8dbb16c9d1804ae4c0ba5e0e74dab7d0dca9223a0685 |
| RemainingCases | e3b6dd21d893e271ee711a61e89ac77da08e9e5e1534d61034d1c5907326f0a4 |
| InfiniteMiddle | c571609e2077d03afc2df884a46452553c83697402f1f6cc7c2d4a2cb5b94606 |
| Candidate four-way reduction, lint only | 3a485384790873030dd901455078fbca9f5c32a9afa7559f0542ecfbb639f9f0 |
