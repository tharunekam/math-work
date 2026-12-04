# Justin Sun catalog audit — 2026-12-03

## Current scope and process
The official repository README currently reports 1,072 problems, including a 50-problem MathDB pilot. The user clarified the intended URL as the official All Problems page; direct Brave inspection confirmed 1,072 entries. No separate 96-entry filter was specified.

Primary references:
- https://github.com/TheJustinSunPrize/awards/blob/main/README.md
- https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md
- https://github.com/TheJustinSunPrize/awards/blob/main/docs/award-process-mathdb.md
- https://github.com/TheJustinSunPrize/awards/blob/main/problems/mathdb-pilot.md

The 50 registered pilot entries use MathDB submission; proof PR/merge is not a claim prerequisite. Other entries retain the legacy catalog PR process. Only complete original-problem mathematical solutions and complete Lean formalizations qualify. Independent formalization of an already solved problem is a formalizer contribution, not discovery of its mathematical solution. Priority and award eligibility require actual contribution evidence, independent of compilation or catalog flags.

## Mechanical catalog scan
- 1,072 index entries.
- 292 non-pilot entries marked Solved / Lean No.
- 462 currently open PRs were fetched from GitHub REST pages 1–5.
- 109 of those 292 entries had no JSP ID mention in the title/body of any currently open PR.
- This does NOT establish absence of prior work. All ten w05 candidates from that reduced list had closed prior submissions, often pointing to existing plby/lean-proofs.
- w05 computed as full SHA256 of exact JSP ID modulo 10 equals 4.

The working audit retained the full retrieved index/catalog/PR snapshot. This committed handoff contains the compact factual catalog-status.csv and independently written source reviews, with direct source links. Public PR bodies and third-party proof source trees are not copied into the handoff.

## Exclusions and source-scope traps

| JSP | Exact source / claim | Audit outcome |
| --- | --- | --- |
| 000078 | Graph chromatic number versus odd cycle lengths | Active formalization PRs #5607, #2285, #797, #769. Exclude for nonduplication. |
| 000154 | Minimum maximal Sidon sets | Active purported complete-solution PR #5531. Exclude for nonduplication pending exact review. |
| 000190 | Erdős #203: exists m>=1 coprime to 6 such that 2^k 3^l m+1 is nonprime for every k,l>=0 | No genuine complete-scope awards PR found. PR626 explicitly proves a different trivial variant; PR3470 maps to wrong Erdős number190. Primary forum lists active workers uona and epassports; author comments report substantial unsuccessful covering searches. Exclude as easy unworked target. |
| 000246 | Erdős #289: for every sufficiently large k, k disjoint, nonadjacent intervals, each length>=2, whose reciprocal sum is1 | Existing finite [2,3] + [6,6] claims are invalid (singleton and missing all-large-k quantifier). No complete solution found; not a one-witness task. |
| 000301 | Golomb powerful pair12167/12168 | Dozens of current formalization PRs. Tractable but already duplicated. |
| 000397 | Erdős #491 additive function bounded gaps ⇒ c log n+O(1) | Existing purported complete plby/lean-proofs source at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, imports 17 substantial modules. PR5443 closed for proxy/ownership, not incorrect theorem. Not fresh formalizer priority. |
| 000572 | Frankl singleton-intersection theorem | Independent full general-k PR79 explicitly rejected as nonpriority to existing plby proof (and outdated toolchain). |
| 000558 | Erdős #686: every N>=2 ratio of disjoint equal-length consecutive products, length>=2 | Nonsquares already proved with k2 using Pell; square cases are genuinely unresolved. N4 is not k2, N9 has k3 witness. A single positive witness does not solve original all-N question. |
| 000859 | Erdős #1033 triangle degree sum | Prior full disproof claim PR519, butterfly blow-up construction, external source baobingzhang/jsp-000859-erdos1033-lean. Not fresh. |
| 000879 | Erdős #1059: infinitely many primes p such that p-k! composite for every1<=k!<p | Catalog drops infinitude. p101 and211 are known examples and do not solve original problem. |
| 000899 | Erdős #1082: planar n-point set no3collinear has >=floor(n/2) distinct distances | Finite disproof would solve primary question. Stronger pinned-distance variant is already false via 8 points, but does not refute global distinct-distance statement. This is a major old open geometry problem, no easy certificate found. |
| 000913 | Erdős #1100 coprime consecutive divisor pairs | Prior PR671 explicitly only lower bound τ_perp>=ω with infinite equality; full asymptotic questions remain open. |

## Primary source links for fresh target selection
- https://www.erdosproblems.com/203
- https://www.erdosproblems.com/forum/thread/203?embed=1
- https://www.erdosproblems.com/289
- https://www.erdosproblems.com/686
- https://www.erdosproblems.com/history/1059
- https://www.erdosproblems.com/1082
- https://github.com/TheJustinSunPrize/awards/pull/79
- https://github.com/TheJustinSunPrize/awards/pull/5443
- https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos491.lean

## Honest selection conclusion
This audit did not identify a verified easy, unclaimed, full-problem cash-prize opportunity. The simple-looking catalog summaries repeatedly omit key original quantifiers, and no-Lean flags often coexist with substantial prior formalizations or active PRs. Choosing a genuine open problem remains possible, but a completion or award cannot be inferred from these screening flags. No problem was remotely claimed, no proof was developed, and no PR/issue was created by this audit worker.

