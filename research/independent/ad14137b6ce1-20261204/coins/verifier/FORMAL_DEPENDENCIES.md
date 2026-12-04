# Lean dependencies for MO 489584

The staged registered module is `OMAStatements.S_mo_489584`; the target is `OMA.S_mo_489584.main`. The staged source SHA-256 is `445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9` and Git blob `a8ebae40168d79b9e4967653916a8150b6326c22`. The registered declaration matched the live brief. Exact bytes were verified at older upstream commit `997e250e2ff63427d0b364ed986f2ab40a5562c9`; the newer commit's path blob remains unverified in this checkout. The staged root uses the upstream placeholder. Supporting Lean proofs do not use that placeholder as a hypothesis.

The pinned build is Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The archived sources below are from math-work commit `0c85459471dfc82f508c9618e60c389e7eba0c18`. These standalone files repeat definitions and earlier lemmas. Importing all four as independent modules would give duplicate declarations. The private `ProtectedCoinMasks` module imports the registered definitions and contains the common `RankStep` body.

| Ingredient | Declaration and status | Source SHA-256 |
|---|---|---|
| Shortest payment and binary alternative | `OMA.CoinMaximum489584.IsShortest`, `shortest_unique`, `shortest_submultiset`, `global_length_bound_at_least_departure`, `binary_or_bounded_shortest_lengths`. All present in the compiled private module. The binary alternative assumes positivity, successor growth, uniqueness, and a shortest choice at each total. | `ProtectedCoinMasks.lean` · `957caa7148c736f4dfa389bd226fa13d1a1f052c1bcd7a5889eab2b509bce198`. Earlier archived standalone classification recorded at `48aca40c55e2462bba55abd8f5d5af833c264d1ce1ab7e5572e637899b81801e`. |
| Tail ceilings and rank-step | `OMA.CoinPredecessor489584.tail_le_predecessor` and `rank_step_ray`. For the ray, the previous rank is $q\ge1$, the new digit $Q$ is absent, all $2^iQ$ through $i=q$ are coins, $2^q Q\le x$, and rank at $x+Q$ is at most $q$. Both declarations are in the private compiled module. | Historical `resume-formal/PredecessorCeiling.lean` · `77cb0566453885973743b610bbca92f56e6982f21d1db7c9af93958ed9298900`; `resume-rankstep/RankStep.lean` · `b989e3a93b23e65c71f448751906a5096b1ccef4bda3f86a7ccdafa42b4f575c`. |
| Failed masks and marker coins | `OMA.CoinMaskRay489584.failed_mask_ray` and `OMA.CoinPredecessor489584.rank_step_ray_of_large_count_change`. Locally preserved standalone sources, with archived exit-zero reports. The former applies to a failed single-center mask; the latter uses a change in the multiplicity of a sufficiently large coin. | `resume-maskray/MaskRay.lean` · `ec30b83e84af9cfc01a48a19131e159b8f03cd547646cbe1cf921fa51947f39d`; `resume-marker/MarkerRay.lean` · `5a9c64b3fdc815f281c9946fea2e6191f251797228ebec34a2fd1e906925d375`. |
| Conditional digit augmentation | `IndependentCoins489584.augment_digit`, `IndependentCoins489584.protect_mask`. Both verified in this run with only `propext`, `Classical.choice`, `Quot.sound`. Both assume `NoLowDyadicRay` explicitly. | `ProtectedCoinMasks.lean` as above; log `937f2d30aa1ea9eb7b7ac40b30f2e6d9372eaa2392fbad4861c0422d81c1dfcc`. |
| Signed block coding | The archive's status reports an exit-zero proof of `OMA.CoinSignedBlocks489584.encode_below` and `encode_block` for the 11-bit/three-terms-per-sign construction. Source was not staged in this checkout. The later 512-bit, pressure and separated-mask constructions are different results. | Archived reported source `audit/signed-block/SignedBlocks.lean` · `dc8e562e4966b347e2fceb0f76de945edb9c2613dae0c3ef42707aed8d03fe87`. |

| Remaining general step | Available evidence and exact scope |
|---|---|
| Positive difference multiplicity at most two | The elementary two-coin tie and arithmetic-progression propagation argument is in `archive/resume-basis/HEIGHT_THREE_CORRIDOR.md` (SHA-256 `025396fe36b4bc5e68d059e74156ab46c25acf67cb66fcdacc403f12cbb15f24`). No general Lean declaration or checked source for this proposition was found in the recovered four files. |
| Impossibility of a rank-at-most-two ray | Same paper. The asymptotic counting argument uses the difference bound, lower and upper square-root counts, and disjoint geometric blocks. The case of rank one also follows directly from unbounded coin gaps. The general Lean reduction from at-most-two to this contradiction remains to be supplied locally. |
| Fractional-to-dyadic transfer | `HEIGHT_THREE_CORRIDOR.md` and `archive/resume-basis/SHARP_SPARSE_CONE.md` (SHA-256 `3a583e3ddbd8cc49201cd2d1f8b5af287185bf5b117c4c4457f0db24cf4ebcd3`) give the general anchor/least-missing-powers argument. The Lean rank-step is a component. The dimension change $s'-h'\ge s-h+1$, room increment, and case of a multi-coin anchor need a general Lean bridge. The live brief reports several special-family Lean window results, including `Isolated585Window`; its recorded archive is not a local general theorem. |
| Aligned-cover bin moments and count | Edge-aligned histogram in `joins/BIN_AUDIT.md`, wide-window recurrence and exact Cauchy upper bound in `joins/WIDE_BIN_AUDIT.md` (SHA-256 `bcac29366482e0373d1481e5431b85fa4808047e0ad97128fb2ce4a60dae62cd`), audited Python and rational row receipts. No corresponding general Lean module is staged. |
| Induction, first-offset bridge and assembly | `joins/FINITE_STARTUP.md` · `de9cc7a3b05a82aa2ca72935cb75d28c8ba8068c013650cc1d696939e993dd60`; `algebra/ONE_SIDED_BRIDGE.md` · `40a24778988bc81732449d12e5ee505c3b8a3858b5a5703b8ae0326092a539fc`. The audited large-height implication and first-offset finite-state certificate are paper/computational results. Finite startup through height 1,999 is incomplete. Full Lean assembly and an original-root checker verdict remain outstanding. |

The source archive manifest is `../archive/source-preservation.json`; historical receipt classifications are in `../archive/CURRENT_STATUS.json` and `../archive/EXACT_FRONTIER.md`. The private accepted certificate is `kernel-receipt.json`. The separate `separated/` directory holds the new signed-run formalization and its own verification evidence.

Update after the frozen 2,000-startup audit: `../algebra/JOINT_BUDGET.md`
and `../joins/JOINT_BUDGET_AUDIT.md` reduce the sufficient finite base to
heights through 1,209. The independently replayed height-eight and
height-nine corridors are complete, as documented in
`../joins/HEIGHT_EIGHT_NINE_AUDIT.md`. Heights ten through 1,209, the
remaining general Lean bridges, and full root assembly are still open.

The subsequent `../weighted-tail/TRANSIENT_STARTUP.md` and its independent
audit reduce the sufficient finite base to height 327. The full frozen
height-ten through height-fifteen ledger now also passed independent
replay. Thus the current finite obligation starts at height sixteen.
These remain paper/computational results. The exact threshold theorem
in `../algebra/EXACT_BALANCED_DUAL.md` has independent paper review and
exact counter crosschecks, but no corresponding Lean module yet.

## Checked separated-mask replacement

`separated/SeparatedCoinDigits.lean` is the compiled module `SeparatedCoinDigits` (SHA-256 `5820a7ca9b7608c353fd0de380c780d9aeb9cf96f186219a5ef60bc7d11c37a3`). Its `IndependentCoins489584.Separated.opposite_runs_improve` builds two width-preserving replacements for opposite top pairs, preserves the signed value, never increases either sign count, and strictly increases the sum of unsigned values.

`separated/SeparatedCoinMasks.lean` imports that module and proves `IndependentCoins489584.Separated.exists_separated_longer` (source SHA-256 `38a7dd9befb6d49e5be00d36ec377597bf0592a41682297eb4d1aef9de27e5da`). Its inputs are finite sets of exponents bounded by $L$, each with cardinality at most $m$, and an exact difference $0<d<2^L$. Input sets may overlap. Its output sets are disjoint, meet the same bounds, and a longer or tied side has no adjacent exponents. The proof establishes existence of the extremal representation, disjointness, the upper-bit constraint and both recoding cases. Arbitrary lists with repeated exponents must first be converted to ordinary masks; signed-digit inputs already meet the finite-set convention. The two compiled results use only `propext`, `Classical.choice`, and `Quot.sound`. Their separate hash-bound receipts are `separated/core-receipt.json` and `separated/full-receipt.json`.
