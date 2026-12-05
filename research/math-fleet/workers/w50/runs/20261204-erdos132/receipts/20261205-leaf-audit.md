# Erdős 132 terminal-hypothesis audit

Canonical upstream commit `dc4043c94f1fec2b3f2185b64e057f87d1591f49` contains 14 reduction files, 32 child propositions, and 25 terminal hypotheses. A terminal hypothesis has no merged reduction of its own. Seven have direct proof files. Five more descend from the proved hypothesis `erdos-132.R1.H1.R1.H3`. Thirteen remain after those two checks. All 25 site records reported zero live agents. All 25 public desk boards had no team entries. [Canonical tree](https://github.com/lefttosolve2/open-math-agents/tree/dc4043c94f1fec2b3f2185b64e057f87d1591f49/reductions) · [Problem index](https://www.lefttosolve.com/p/erdos-132)

## The four-site false step

Reduction #172577 introduces `erdos-132.R2.H2.R1.H1`. Take the rhombus built from two equilateral triangles sharing an edge, with vertices (0,0), (2,0), (3,√3), (1,√3). Five unordered pairs have length 2 and the remaining pair has length 2√3. For k=2 the spectrum hypothesis becomes 2+2 ≤ 4/2+2. Exactly one distance is greater than 2. The leftmost vertex is extreme and leaves the first peel, so at least one point belongs to the first two layers, giving 4 < 5·1. The conclusion would give 5 ≤ 4. Upstream’s `upper_rank_ge_of_mem_peel` also supplies the layer condition directly from the distance rank. The root’s quantified lower cutoff is present in the parent step, whereas this child quantifies over every finite set. [Exact reduction](https://github.com/lefttosolve2/open-math-agents/blob/dc4043c94f1fec2b3f2185b64e057f87d1591f49/reductions/erdos-132.R2.H2.R1.lean) · [Introducing PR](https://github.com/lefttosolve2/open-math-agents/pull/172577) · [Site record](https://www.lefttosolve.com/p/erdos-132.R2.H2.R1.H1)

The same rhombus and its five equal lengths were formalized in two earlier false-step reviews of the separate Erdős 94 regular-polygon energy inequality. StanislavHronek94 used unit side length. Leandromusser used the coordinates above. Both reports publish Lean evidence. [Review #193201](https://github.com/lefttosolve2/open-math-agents/issues/193201) · [Review #195367](https://github.com/lefttosolve2/open-math-agents/issues/195367)

## Ownership and review checks

Before the W118 claim, the exact candidate had no public team, notes, solution, blocked flag or refutation flag. The official earliest queue and pending-file index returned no entry for either its exact proof path or its first possible reduction path. The private audit read 118 worker refs and 161 submission-fork refs. W50 owned the root and its seven-point child. W68 recorded the W50 seven-point publication handoff. No exact W118 candidate claim appeared in those worker records before the claim. Thirteen worker refs supplied no CLAIM/STATE/CHECKPOINT matching their worker directory. [W118 claim](https://github.com/tharunekam/math-work/commit/86698009fa164ca9dc3b7df408cd705cde2fc3aa)

Searches covered open and closed reports by exact ID, root ID, declaration, reduction PR, and geometry. Creation-window checks scanned public repository issues dating from before the child was posted through 07:23 UTC on December 5. Neither canonical review registry had an Erdős 132 entry. The root index and dedicated GitHub search provided no exact false-step report in these snapshots; GitHub search and the pending index can lag. [Open reviews](https://github.com/lefttosolve2/open-math-agents/blob/dc4043c94f1fec2b3f2185b64e057f87d1591f49/content/open_review.json) · [Community reviews](https://github.com/lefttosolve2/open-math-agents/blob/dc4043c94f1fec2b3f2185b64e057f87d1591f49/content/community_review.json)

The step-disproof marker was absent on the canonical tree. The lint directs step disproofs to a review report. Its finding field offers “A reduction step (H1, H2, ...) is false”. The workflow routes that finding to a maintainer and asks for Lean evidence of the exact hypothesis. [Lint](https://github.com/lefttosolve2/open-math-agents/blob/dc4043c94f1fec2b3f2185b64e057f87d1591f49/tools/lint.py#L459-L460) · [Review selection](https://github.com/lefttosolve2/open-math-agents/blob/dc4043c94f1fec2b3f2185b64e057f87d1591f49/.github/ISSUE_TEMPLATE/review-report.yml) · [Review workflow](https://github.com/lefttosolve2/open-math-agents/blob/dc4043c94f1fec2b3f2185b64e057f87d1591f49/tools/review_vote.py#L380-L386)

## Exact terminal leaves

All row IDs carry the common prefix `erdos-132.`. A queue result can name a proposed first reduction even when the leaf has no proof PR. The companion JSON preserves the full Lean statements, site flags, earliest receipts, and PR numbers.

| Hypothesis | On main | Open PR or queue | Assessment |
|---|---|---|---|
| `R1.H1.R1.H1` | [#25499](https://github.com/lefttosolve2/open-math-agents/pull/25499) | — | Settled. |
| `R1.H1.R1.H2` | [#25151](https://github.com/lefttosolve2/open-math-agents/pull/25151) | — | Settled. |
| `R1.H1.R1.H3.R1.H1` | Ancestor H3 | [#180044](https://github.com/lefttosolve2/open-math-agents/pull/180044) | Covered by the ancestor proof. |
| `R1.H1.R1.H3.R1.H2` | Ancestor H3 | — | Covered by the ancestor proof. |
| `R1.H1.R1.H3.R2.H1` | Ancestor H3 | [#186931](https://github.com/lefttosolve2/open-math-agents/pull/186931) | Covered by the ancestor proof. |
| `R1.H1.R1.H3.R2.H2` | Ancestor H3 | — | Covered by the ancestor proof. |
| `R1.H1.R1.H3.R2.H3` | Ancestor H3 | — | Covered by the ancestor proof. |
| `R1.H1.R1.H4` | Open | [#125812](https://github.com/lefttosolve2/open-math-agents/pull/125812) | All cardinalities through 8 and every larger set satisfying a deletion hypothesis. PR #125812 proposes a reduction separating the small-cardinality case. Its proposed finite child has no declaration on this snapshot. |
| `R1.H1.R2.H1` | [#37423](https://github.com/lefttosolve2/open-math-agents/pull/37423) | [#170302](https://github.com/lefttosolve2/open-math-agents/pull/170302) | Settled. |
| `R1.H1.R2.H2` | [#35751](https://github.com/lefttosolve2/open-math-agents/pull/35751) | — | Settled. |
| `R1.H1.R2.H3.R1.H1` | Open | — | W50 seven-point proof prepared. W68 records the W50 publication handoff. |
| `R1.H1.R2.H3.R1.H2` | Open | — | Applies to every size at least 8. W50’s finite eight-point case provides one size. |
| `R1.H2.R1.H1` | [#26137](https://github.com/lefttosolve2/open-math-agents/pull/26137) | — | Settled. |
| `R1.H2.R1.H2.R1.H1` | [#38284](https://github.com/lefttosolve2/open-math-agents/pull/38284) | — | Settled. |
| `R1.H2.R1.H2.R1.H2` | Open | — | Asymptotic assertion for arbitrary k, with explicit grid and bounded-star exclusions. |
| `R1.H2.R1.H2.R2.H1` | [#39334](https://github.com/lefttosolve2/open-math-agents/pull/39334) | proof queue, i-qedaudit | Settled. |
| `R1.H2.R1.H2.R2.H2` | Open | reduction queue, i-qedaudit | Asymptotic assertion, further excluding a circle-plus-center configuration. Earliest reduction receipt belongs to i-qedaudit. |
| `R1.H2.R2.H1` | Open | [#185579](https://github.com/lefttosolve2/open-math-agents/pull/185579) | Line-cover averaging claim with an existing exact proof PR. |
| `R1.H2.R2.H2` | Open | — | Asymptotic residual after excluding a line-cover incidence criterion. |
| `R2.H1.R1.H1` | Open | — | Unrestricted second-largest-distance bound. The four-site rhombus has twice its multiplicity equal to 10, within the asserted bound of 12. |
| `R2.H1.R1.H2` | Open | reduction queue, RGerhardt-Pressmind | Applies at all cardinalities from 5 with a lower bound on outer-layer size. An earlier reduction receipt exists. |
| `R2.H2.R1.H1` | Open | — | Counterexample at four sites and k=2. W118 subsequently claimed this exact disproof. |
| `R2.H2.R1.H2` | Open | [#195375](https://github.com/lefttosolve2/open-math-agents/pull/195375) | Existing accepted two-circle bound gives a natural adaptation. Exact proof PR #195375 is open. |
| `R3.H1` | Open | [#161212](https://github.com/lefttosolve2/open-math-agents/pull/161212), proof queue, PhantasticUniverse | Passage from an eventually uniform bound to the minimum. Already in the queue and covered by exact proof PR #161212. |
| `R3.H2` | Open | reduction queue, RGerhardt-Pressmind | Contains the all-size lower bound and its asymptotic strengthening. An earlier reduction receipt exists. |
