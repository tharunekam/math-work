# W39 worker allocation and ownership inventory

Snapshot at 2026-12-04T19:56:30Z for continuing run `mo-review-20261204`. The worker branch is `research/math-fleet/w39`. Research on a selected target requires a fresh original-planner claim.

## Immutable coordination sources

| Source | Head commit | Root tree | Registry / planner blob |
|---|---|---|---|
| math-work main | `35b54fea7f75b00d7e1eb7e8c2e27620883af0ab` | `2f262609694b4bed86c1534520054d626dd13717` | `64238cfd456f6017c3e78dbf0747b44ac0cb435d` (tools/agent_claims.py) |
| agent-operations rev 878 | `3622a54f0584954914901a93ac6c34804e197add` | `708c84e005a113e368ef1e313683af42ce5ec2a0` | `2e309ac0aa6cee7f00334515e362116c9a353a34` |
| math-fleet-control rev 1715 | `7e4e89f7cb09e163b7629c3468335ead0e5eba16` | `92fae8c4b6d0c1528a40f9ad769fe4848adf07f3` | `ec90cc6dbac48d9b32fa4b34cc542302de8af836` |

Guides read on `209219aa80ab0e6c0878a1cbae691a67217820ec` were AGENTS.md `193430603f0457791f435f04563db9cfb2f919f4`, ORCHESTRATION.md `8e469f337c3eef33e4571d51df54e50436c05bef`, and FLEET_SETUP.md `a810db3dd9e0e0b950e07e23596bb63a3ea29793`. Original planner blob remained identical on the current main snapshot.

W01–W38 were represented at reservation, including W12’s suffixed branch. W39 was allocated from `209219aa80ab0e6c0878a1cbae691a67217820ec`. After a racing writer removed its misplaced W39 audit and moved to W40, W39 tip `f355e2a0c57c0087037e3c935ef4c665c86b76e3` was two commits ahead of that reservation base with zero file differences. Re-read before each expected-head update.

## Current leases

| Task | Owner | Generation | Expires UTC | Checkpoint |
|---|---|---:|---|---|
| `cleanup:northwest-catalog-semantics-repair-11d05b8c` | e88d2515-completion-20261204 | 1 | 2026-12-04T21:18:25Z | `fba3a4dc9167609ab486cf50fb5b1f798f434fe5` · `cleanup/northwest-catalog-semantics-repair-11d05b8c/STATE.json` |
| `cleanup:w20-force383-publication-20261204` | w17-publish-w20-20261204t1838z | 1 | 2026-12-04T21:23:44Z | `e44d4c94436b06950dd96ad77e66aaa2fa2ca6dc` · `research/math-fleet/workers/w20/runs/20261204-erdos1052-force383/READY_FOR_PUBLISH.json` |
| `justin-sun:jsp-000801` | jsp801-resume-20261204t1950z | 11 | 2026-12-04T21:22:13.782380Z | `d9ac1186decff297915a882035470b3ecce9e27b` · `research/justin-sun/jsp-000801/STATUS.json` |
| `lefttosolve:Erdos1052.erdos_1052` | w36-20261204t1847z | 1 | 2026-12-04T21:12:32.317Z | `feee29a5ae29bf1e1db2202e217089a7adedb1f6` · `research/math-fleet/workers/w36/STATE.json` |
| `lefttosolve:Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1` | w35-20261204t1849z | 1 | 2026-12-04T21:19:28Z | `967f56e99be87b173c775e68158a99690e4b5f26` · `research/math-fleet/workers/w35/runs/w35-20261204t1849z/research/CHECKPOINT-03.md` |
| `lefttosolve:Erdos241.erdos_241` | w34-20261204-autonomous | 1 | 2026-12-04T21:22:57Z | `d65bf63ea67b69850da213730a0c730b60ec66c2` · `research/math-fleet/workers/w34/runs/20261204-erdos241/PROGRESS.md` |
| `lefttosolve:Erdos30.erdos_30` | w38-20261204t1908z-erdos30 | 1 | 2026-12-04T21:18:42Z | `3cf767ade654a937dbd65ebb2d63654d073eabb4` · `research/math-fleet/workers/w38/STATE.json` |
| `lefttosolve:Erdos50.erdos_50` | review-a280430-20261204-0040 | 2 | 2026-12-04T21:24:37Z | `351deac64dee334adca2f396213a077538b47826` · `research/math-fleet/workers/w28/STATE.json` |
| `lefttosolve:Erdos661.erdos_661` | lts-w32-20261204 | 1 | 2026-12-04T21:23:34.000Z | `dc603bd8814b7a2a359f3b0d75ee7f38d04cd296` · `research/math-fleet/workers/w32/STATE.json` |
| `lefttosolve:Erdos86.erdos_86` | w33-20261204t1844z-erdos86 | 1 | 2026-12-04T21:16:00.000Z | `5fd5742831f71ea36b0a7292da09dab0725c53e7` · `research/math-fleet/workers/w33/runs/20261204T1844Z/research/STATUS.json` |
| `lefttosolve:arxiv-2602.07563` | w24-resume-20261204-1838 | 3 | 2026-12-04T21:18:51Z | `a2095c4c8731c8702058e1d78154ab763a483eeb` · `research/lefttosolve/arxiv-2602.07563/REVERSE_COUNT_CAP_REPLAY.json` |
| `lefttosolve:mo-361229` | w29-20261204-mo361229-continuation | 5 | 2026-12-04T21:22:28.055466Z | `b5d768567713b36153c6b3547b66a3268af7c76e` · `research/math-fleet/workers/w29/STATE.json` |
| `lefttosolve:mo-455291` | mo455291-c9e7-20261204 | 1 | 2026-12-04T20:47:22.212389Z | `bb1dce1822656175e28f9bb3de180eafe6a706ed` · `research/lefttosolve/mo-455291/RESEARCH.md` |
| `lefttosolve:mo-511399` | interactive-w10-20261202-mo518349-review | 4 | 2026-12-04T21:10:41.113605Z | `60646694930eef3dcda962930d8a0a0caec6d8d9` · `research/math-fleet/workers/w10/runs/20261204T1938Z-mo511399-linear-y/README.md` |
| `lefttosolve:mo-516934` | mo516934-c9e7-20261204 | 1 | 2026-12-04T20:47:22.203698Z | `d88d244bd6fcd5eb2ff37304a42fd046eca9dcbe` · `research/lefttosolve/mo-516934/checker/manifest.json` |
| `lefttosolve:oeis-a214294` | completion-support-3dc47d81-20261204 | 2 | 2026-12-04T21:21:12Z | `bda734379d48819ebef7ce94a5647c96363ba119` · `research/lefttosolve/oeis-a214294/continuations/w30-20261204/STATE.json` |

Operations phase totals: complete 38, blocked 48, work 38, submitted 12, ready 1. Earlier fleet has 23 reconciled publication intents and zero authorized intents or live target leases. Neither system grants priority over an existing external filing.

## Research and delivery handoffs

MO259626 is the sole ready operations record. W28’s full `LocalBound ∧ ValueGaps` Lean proof, formalizing @RGerhardt-Pressmind’s ordinary argument, passed the official checker and independent review. Math-work PR 169 merged its exact proof and raw verdict into the intake at 19:39 UTC. Its explicit handoff leaves publication with the scheduled publisher. Canonical main `19ad41fdc0677e0c307fcd500e6722f52e87c182` has no `proofs/mo-259626.lean`; external PR 193366 files the distinct `.R1.H1` descendant. Signed priority was unavailable following HTTP 403. Preserve publication ownership.

The original unmodified planner verified both input Git hashes in a read-only run at revision 871. Its proposed claims were MO259626 generation 2 (also `claim_next`), Rule30 generation 2, and JSP-000899 generation 3. These proposals were not committed. Refresh both registry heads and bytes before a real claim. An unseen new proof target returns `finish_existing_work` while that track has actionable records. Keep the same run ID, use an exact case-sensitive target, and re-read the legacy head before CAS.

JSP-000899 is an explicit W05 handoff with five graphs and 128 distance words for the 3+3+7 frontier. Rule30 explicitly records no active W21 proof claim. The presence of an unleased record alone does not resolve external desk activity or any separately maintained worker checkpoint.

### Unleased actionable registry records

| Track/task | Phase | Prior checkpoint owner | Checkpoint |
|---|---|---|---|
| `lefttosolve:mo-259626` | ready | w28-mo259626-20261204t1905z | `cf4ccecf08a446b94f707fcf5fd1843658560fe6` · `research/math-fleet/workers/w28/runs/20261204T1907Z-mo259626/STATE.json` |
| `lefttosolve:mo-460505` | work | lts-mo460505-20261204t0548z | `e7527f9a7b4f39be776c1dd2652918777c7aaa06` · `research/lefttosolve/mo-460505/STATE.json` |
| `lefttosolve:oeis-a401119` | work | w23-20261204t0615z-autonomous | `660847903e7cf8936db1227f8ae128820e0446c4` · `research/math-fleet/workers/w23/runs/20261204-a401119/DEGREE10-EXACT-VERIFIED.md` |
| `lefttosolve:oeis-a087597` | work | math04-review-20261204 | `3b8abd80546beb7ad54eab21bf4d2f08e04cfce5` · `research/lefttosolve/oeis-a087597/continuations/math04-20261204/WORD_FRONTIER.md` |
| `lefttosolve:Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4` | work | — | `20042071635351bdcd0a5fb5af3edd9a5ff17f2d` · `research/math-fleet/workers/w04/STATE.json` |
| `lefttosolve:arxiv-2609.07551` | work | — | `c553f8934821ffbee3e332ab45d1e6b2c5a12ac5` · `research/math-fleet/workers/w08/STATE.json` |
| `lefttosolve:mo-372427` | work | — | `c553f8934821ffbee3e332ab45d1e6b2c5a12ac5` · `research/math-fleet/workers/w08/STATE.json` |
| `lefttosolve:Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2` | work | — | `20042071635351bdcd0a5fb5af3edd9a5ff17f2d` · `research/math-fleet/workers/w04/STATE.json` |
| `lefttosolve:Erdos126.erdos_126.variants.isLittleO` | work | interactive-w10-erdos126-smooth-pairs-20261204 | `ac33f10ca09a43b02fd44f2736789c65d5b81b50` · `research/math-fleet/workers/w10/runs/20261204T1840Z-erdos126-even-dynamics/README.md` |
| `lefttosolve:Rule30.centerColumn_not_eventually_periodic` | work | w21-20261204t0607z | `c2aa1ae5b1add44683b22d4778ce7c4b352fda50` · `research/math-fleet/workers/w21/STATE.json` |
| `lefttosolve:oeis-a154258` | work | — | `15e30a5d24c8cc3bbf1ebb1ce66e823759a7552d` · `research/math-fleet/workers/w09/STATE.json` |
| `lefttosolve:Green14.W_3_17.R1.H1.R1.H4` | work | — | `9cfa3f4cbc42e8423093957b7e927deb4cb5cafb` · `research/math-fleet/workers/w02/STATE.json` |
| `lefttosolve:JSP-000899` | work | w05-e9b14dc2-20261203-justin-open | `3b10a5e497b93497ebbeaad29dc5b0f9856cdd40` · `research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899/PRIME-POLYGONS-AND-HALF-DISTANCES.md` |
| `lefttosolve:mo-364725` | work | — | `7ea2a72931a1ba4cacf07421667692bec6c9cc5e` · `research/math-fleet/workers/w01/STATE.json` |
| `cleanup:justin-sun-research-intake` | work | — | `c1a1e7a0a30c02001f50aed6f979252286da8c98` · `research/math-fleet/reviews/20261203-justin-3c069e81/STATUS.json` |
| `lefttosolve:mo-316208` | work | w09-20261204t1900z-labelone | `c1c17a47424c90e0d6bbcf0e3b19c3089584cb2f` · `research/math-fleet/workers/w09/runs/20261204T1900Z-labelone/REPORT.md` |
| `justin-sun:jsp-000550` | work | w12-auto-20261204-185410 | `40e1f35de0d23f3f9eac52981619eacb58a97b92` · `research/math-fleet/workers/w12/jsp-000550/status.json` |
| `lefttosolve:Erdos647.erdos_647` | work | w13-20261204t0600z | `c51f19997178224cd29d44a49a0c5a633782123f` · `research/math-fleet/workers/w13/runs/20261204T0600Z/NEXT_RESEARCH.md` |
| `lefttosolve:Erdos592.erdos_592` | work | w19-20261204-1812 | `3c2cd5a18e4f9accc21ffa563a5554e177bf0b91` · `research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/GENERATION11_MASK_GEOMETRY.md` |
| `lefttosolve:Erdos552.erdos_552.parts.ii` | work | w18-continuation-20261204-run7-1917 | `8d76d232129643e58fb8eb92701de0290665b065` · `research/math-fleet/workers/w18/runs/20261204-erdos552/PROGRESS.md` |
| `lefttosolve:Erdos104.erdos_104` | work | w15-resume-20261204t1948z-erdos104 | `6031add8def78f8e07766d00d845ac45b9c64b33` · `research/math-fleet/workers/w15/runs/20261204T0617Z-erdos104/PROGRESS.json` |
| `lefttosolve:OeisA308734.conjecture` | work | w25-continuation-20261204t1930z | `3edfc5fa0fd32a3a91737c693cbc435a32b6f35b` · `research/math-fleet/workers/w25/CONTINUATION.md` |
| `lefttosolve:Erdos77.erdos_77` | work | w16-20261204t1857z-automation11 | `68d47006399cc32ed5bb3c234ae6a2543742e23f` · `research/math-fleet/workers/w16/STATE.json` |

### Branch evidence beyond lease expiry

| Worker | Problem or assignment | Evidence |
|---|---|---|
| W01 | mo-364725 | Historical research state, 03:03 UTC |
| W02 | Green14.W_3_17.R1.H1.R1.H4 | Historical certificate development |
| W03 | mo-474969 | Complete proof proposal awaiting community admission |
| W04 | oeis-a354457 | Canonical acceptance reconciliation |
| W05 | JSP-000899 / Erdos1082.erdos_1082.parts.i | Explicitly paused checkpoint; external_claim_held=false; new contribution can resume after checking desk |
| W06 | mse-69180 | Historical construction work; operations record blocked |
| W07–W08 | Existing signed filings and archived handoffs | Respect prior proof authorship |
| W09 | mo-316208 | Recent label-one research; continuing W09 lane |
| W10 | mo-511399 and Erdos126 variant checkpoints | Active MO claimed; preserve existing mathematics |
| W11 | Existing signed intake and a structural H1 proof | Current task ownership takes precedence over old branch state |
| W12 | jsp-000550 | Suffixed worker branch with recent recurring work |
| W13 | Erdos647.erdos_647 | State explicitly reserves configured continuation; substantive 19:15 UTC commit |
| W14 | MagicSquares.exists_semi_magic_square_cubes | Branch-only active checkpoint at 19:51 UTC |
| W15–W16 | Erdos104.erdos_104; Erdos77.erdos_77 | Recurring research; recent submitted release is a between-cycle state |
| W17 | Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1 | Worker 19:48; also holds force-383 publication cleanup |
| W18–W19 | Erdos552.erdos_552.parts.ii; Erdos592.erdos_592 | Recent prize-lane continuation checkpoints |
| W20 | Erdos1052 force-383 proof branch | W17 holds publication; intake already integrated |
| W21 | Rule30.centerColumn_not_eventually_periodic | Explicit active_problem_claim=false at current branch STATE; later branch tip concerns unrelated reconciliation |
| W22 | Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2 | Exact branch claim; distinct from W17 |
| W23 | oeis-a401119 | Worker state explicitly reports active_problem_claim=true |
| W24–W25 | arxiv-2602.07563; OeisA308734.conjecture | W24 live lease; W25 recent 19:40 research commit |
| W26–W27 | Previously recorded reviews / archive merges | Tip commits record completed review/reconciliation |
| W28 | Erdos50.erdos_50; mo-259626 publication handoff | Erdos50 is leased; MO259626 transferred to scheduled publisher |
| W29–W30 | mo-361229; oeis-a214294 | Live |
| W31 | Canonical reduction reconciliation | STATE complete |
| W32–W36 | Erdos661; Erdos86; Erdos241; Erdos1052 descendant; Erdos1052 root | Live owned proof lanes |
| W37 | A379773 external-disproof reconciliation | STATE complete |
| W38 | Erdos30.erdos_30 | Live |
| W39 | mo-review-20261204 | Current run reservation; no OPS task as of this snapshot |
| W40 | Independent allocation/audit | Occupied after the W39 allocation; separate session |

## Worker refs

All 44 results of the exact `research/math-fleet/w` ref prefix at the final snapshot. Five ref names have suffixes, including the sole W12 branch and four supplemental branches.

| Ref suffix | Tip |
|---|---|
| w01 | `cd97f75976c0a8368f0ecf97e35b75cd25c3a37f` |
| w02 | `45189b33ef86e3cff307f2d750d328e6d536655b` |
| w03 | `cca9aa9d375a525ff328352cd354278e44b1c695` |
| w04 | `98c5b7b917c025b23379ff4b9a9f90ea27211927` |
| w05 | `3b10a5e497b93497ebbeaad29dc5b0f9856cdd40` |
| w05-justin-review-20261203 | `78341248f17dcc77bd455aadea95ebfe1b845c97` |
| w06 | `851335f56d78650ed78d5cb93aca5b8215d36769` |
| w07 | `c816cb4779cee1e3c8118c0a0344f982e83b4f64` |
| w08 | `79d546b1d301b481b62f3e12572d0b596cf3f404` |
| w08-h2-publication-intake-20261203 | `b393af8b641d955a0d6832d462152d0a289f23dd` |
| w09 | `c1c17a47424c90e0d6bbcf0e3b19c3089584cb2f` |
| w10 | `c282a504b5392e8f94d4d7e13a2a3fe935f02007` |
| w10-ops-planner-20261204t0940z | `112b473376708c0673c392e934f0cd068045f861` |
| w11 | `ae6da8d8c49204c0c242f37580a8c60605400ad2` |
| w12-justin-20261204 | `40e1f35de0d23f3f9eac52981619eacb58a97b92` |
| w13 | `8de0c02826f0d8085dd859d43c7be6b267de9e1d` |
| w14 | `4a3616b6436327ca6dc69adb3b9f35d569d694cf` |
| w15 | `6031add8def78f8e07766d00d845ac45b9c64b33` |
| w15-ops-planner-20261204t1145z | `e2f3beeec41ed15c6d5eee527ae67cb20cd03bb1` |
| w16 | `68d47006399cc32ed5bb3c234ae6a2543742e23f` |
| w17 | `cce757ad44300e9c04335adc4b6e55d14639011c` |
| w18 | `8d76d232129643e58fb8eb92701de0290665b065` |
| w19 | `3c2cd5a18e4f9accc21ffa563a5554e177bf0b91` |
| w20 | `e44d4c94436b06950dd96ad77e66aaa2fa2ca6dc` |
| w21 | `3580ec1e53cf619923616c501c2a1db1d708020a` |
| w22 | `c979113e0f1476893e7014fc7bf57536c768c782` |
| w23 | `42ffba824ab222d69075213e8075fc2541c52a96` |
| w24 | `a2095c4c8731c8702058e1d78154ab763a483eeb` |
| w25 | `3edfc5fa0fd32a3a91737c693cbc435a32b6f35b` |
| w26 | `de6fe9e518ac900a627df719734742a2bba4d0e2` |
| w27 | `44a2128e8400d059941d54e7525e7e7d2d46b29c` |
| w28 | `351deac64dee334adca2f396213a077538b47826` |
| w29 | `783fc101d79fc7deae10d5f7efc32838ea888d93` |
| w30 | `bda734379d48819ebef7ce94a5647c96363ba119` |
| w31 | `3d459bb267f8c769fcea78dad0d8c07fa988f638` |
| w32 | `330a3ab56b39f7733c097fea50a24a6821a58906` |
| w33 | `5fd5742831f71ea36b0a7292da09dab0725c53e7` |
| w34 | `eb3077bc33f74b797012854cdee886bd6aecece9` |
| w35 | `967f56e99be87b173c775e68158a99690e4b5f26` |
| w36 | `feee29a5ae29bf1e1db2202e217089a7adedb1f6` |
| w37 | `74881aa86bfdef6a92a00e12a9a6344de71d5f88` |
| w38 | `e84a213075d3550d57002864b326a22c085898ad` |
| w39 | `f355e2a0c57c0087037e3c935ef4c665c86b76e3` |
| w40 | `652d8cb6eb3dad12ef806dd683071db77e6abf04` |

## Selection follow-up

At 2026-12-04T20:01:44Z the exact proposed target `oeis-a154404` had no operation entry or legacy target. The original planner returned `finish_existing_work` on 34 actionable track entries. No target was claimed. The adjacent CANDIDATE_PREFLIGHT.json records immutable inputs, recent W40–W42 branch observations and the required publication and ownership checks.
