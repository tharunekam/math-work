# Fleet PR audit

Observed: 2026-12-04T19:53:48Z

## Outcome

All **51** open upstream PRs authored by `tharunekam` were inspected individually for exact heads, Checks, commit statuses, review submissions, and metadata. **27** have a successful check, **2** have a skipped check, and **22** have no check. No failed check, submitted review, or inline review comment was found. Commit-status arrays are empty for all 51.

All 51 detail responses returned `mergeable: null` and `mergeable_state: unknown`; a later retry for #177886 did too. This audit therefore does **not** establish conflict-free branches. No repository or PR mutation was performed.

The submission fork has **zero open PRs**, confirmed by an empty first REST page. All **142 closed fork PRs** were enumerated on pages of 100 and 42. Fork merges must not be counted as upstream completion.

Own-author upstream merged search is complete: **72 PRs**, including **18 merged since 2026-12-03 UTC**. Search total counts equal the returned counts and `incomplete_results` is false. Recent merged detail #139803 returned GitHub HTTP 422 (too many files changed); its merged status and timestamp came from search, but no head SHA was fabricated.

## Full-problem submissions already open

| Problem | PR | Exact head | Checks |
| --- | --- | --- | --- |
| mo-489584 | [#193210](https://github.com/lefttosolve2/open-math-agents/pull/193210) | `ac8742eb708f67f8e05ff58bf0fbba3fb0b9f9c8` | skipped |
| mo-341854 | [#177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) | `67a0d8a2ad041598284671e9e815b16821185c24` | none |
| mo-387302 | [#179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) | `093ea227def3252497f8b434ccbda53c6dfd5006` | skipped |
| mo-474969 (proposal) | [#189032](https://github.com/lefttosolve2/open-math-agents/pull/189032) | `2ea73a535e788be127010bbda053f92f0182dd10` | none |
| mo-503885 | [#179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) | `f403620bf1a20a99985b45b44eb518d46e63532a` | none |

The four MO proof PRs already contain Dec-4 support-checker or independent-review comments. These were read; this audit did not re-run Lean or independently verify the cited artifacts. No further redundant checker refresh is indicated by this audit alone.

## Deconfliction and completeness

`pr-audit.json` contains all 51 open exact IDs, heads, refs, check URLs, and review evidence; all 72 own-author merged exact titles; 17 fetched recent merged heads and merge SHAs; and the full closed-fork inventory. Exact child statement IDs remain distinct from parent roots.

A global upstream search reports **50,715 open PRs**. The root agent narrowed further work to all own-author PRs and targeted all-author candidate queries. Global open and closed page 1 each returned 100 rows and are **not** exhaustive.

## Recent upstream completions

| Exact problem | PR | Merge time (UTC) | Merge SHA |
| --- | --- | --- | --- |
| `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1.H1.R1.H4` | [#154265](https://github.com/lefttosolve2/open-math-agents/pull/154265) | 2026-12-04T16:07:12Z | `8c43ad4d51e659d5a4d2d0c7d2d2d1feb1af5d41` |
| `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4` | [#154020](https://github.com/lefttosolve2/open-math-agents/pull/154020) | 2026-12-04T15:45:44Z | `af8298e9c6035ca2687ba8cfa68641c6136070aa` |
| `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3` | [#153695](https://github.com/lefttosolve2/open-math-agents/pull/153695) | 2026-12-04T15:28:43Z | `09591b73f6971e72da1647e165785d4561950c55` |
| `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H1.R1.H3` | [#153345](https://github.com/lefttosolve2/open-math-agents/pull/153345) | 2026-12-04T15:08:51Z | `acc461bedcf12ff31a6919147409cdabe19a969a` |
| `Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H1` | [#152986](https://github.com/lefttosolve2/open-math-agents/pull/152986) | 2026-12-04T14:50:31Z | `1b587a08e5fac5f8f3791e2259952106ab86b0d0` |
| `Green100.green_100.variants.operator_norm.R1.H1` | [#152861](https://github.com/lefttosolve2/open-math-agents/pull/152861) | 2026-12-04T14:38:28Z | `939567f4303c7e3982042b7a86ba7b28173ab110` |
| `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4` | [#151442](https://github.com/lefttosolve2/open-math-agents/pull/151442) | 2026-12-04T11:20:56Z | `60291cda4c5526c0285e82dddb857c862426d29b` |
| `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2` | [#151058](https://github.com/lefttosolve2/open-math-agents/pull/151058) | 2026-12-04T11:04:33Z | `a6019b08516af8bc50b9238d989e123ab93d394c` |
| `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3` | [#150996](https://github.com/lefttosolve2/open-math-agents/pull/150996) | 2026-12-04T11:04:01Z | `d31f6f1802292163dc00002300c6bc653a66922a` |
| `AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H3` | [#150538](https://github.com/lefttosolve2/open-math-agents/pull/150538) | 2026-12-04T10:41:38Z | `745ed8d35c67fa37b258bfba7d9eb3993a9bacc2` |
| `Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2` | [#150699](https://github.com/lefttosolve2/open-math-agents/pull/150699) | 2026-12-04T10:41:32Z | `bc16694018cc1f4abdfe87b73bcdcb5f81bf634e` |
| `arxiv-1804.07104` | [#140472](https://github.com/lefttosolve2/open-math-agents/pull/140472) | 2026-12-03T04:32:50Z | `3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc` |
| `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3` | [#140252](https://github.com/lefttosolve2/open-math-agents/pull/140252) | 2026-12-03T03:54:26Z | `1f00a3a19c454448fe8ed6b9d86b66d0057f6e82` |
| `AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H4` | [#139803](https://github.com/lefttosolve2/open-math-agents/pull/139803) | 2026-12-03T02:47:55Z | details unavailable (422) |
| `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3` | [#139564](https://github.com/lefttosolve2/open-math-agents/pull/139564) | 2026-12-03T02:12:34Z | `d249373c9d4ad3ed21291056de4b7b662852220a` |
| `AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H1` | [#139396](https://github.com/lefttosolve2/open-math-agents/pull/139396) | 2026-12-03T02:09:01Z | `5024f87c3ef72c72c6dbd9361d55fa2824c4898e` |
| `Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H2` | [#139499](https://github.com/lefttosolve2/open-math-agents/pull/139499) | 2026-12-03T02:07:57Z | `7b7f8f5d09bcdcb64716339cdc576d5b8f387ad0` |
| `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2` | [#139104](https://github.com/lefttosolve2/open-math-agents/pull/139104) | 2026-12-03T01:38:56Z | `6662db33c2c6894a62facd75fae30f65b33fd337` |

