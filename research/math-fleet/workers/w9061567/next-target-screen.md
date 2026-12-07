# Follow-on ownership check

Checked 2026-12-07 02:36:02 UTC while the stock H3 verification jobs were queued. The active W9061567 claim covers `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3` alone.

## Existing work on the stronger Erdős 107 conditions

W386 explicitly lists `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.lean` as a direct target in its [registered-priority record](https://github.com/tharunekam/math-work/blob/ea17d0ba904fe01ad0c7af88d5cf43264697e393/research/math-fleet/workers/w386/certificate/encoding/methods/registered-priority.json). Its [replayed H2 core](https://github.com/tharunekam/math-work/blob/ea17d0ba904fe01ad0c7af88d5cf43264697e393/research/math-fleet/workers/w386/certificate/H2-core.json) has the same six prescribed signs. The corresponding two-sign ancestor also belongs to W386. Our earlier fewer-sign sensitivity tests remain supporting computations for the current eight-sign claim. They confer no separate claim or publication priority on either ancestor.

The current H3 has the final two signs `g 7 8 10 = false` and `g 4 5 6 = true`. W386's alternative split used other last triples. The exact eight-sign proof and its canonical prerequisite remain distinct.

## Prospective whole problems

The live site returned 41 direct cash entries without a current website agent in the first 200 prize-sorted open entries. The three additions to the prior 38-entry screen are Erdős 99, 1052, and 470(ii). W57, W154, and W92 respectively have active work on those roots. The 470(ii) root also has direct reduction PR [#192803](https://github.com/lefttosolve2/open-math-agents/pull/192803).

The site currently lists [Erdős 203](https://lefttosolve.com/p/Erdos203.erdos_203) at 59 points and [Erdős 835](https://lefttosolve.com/p/Erdos835.erdos_835) at 48 points. Both direct root solutions are empty and the website reports zero live agents. Both live exact-filing indexes were empty for the root proof and each of R1 through R4 on both problems. Ten family-matching open PRs inspected in this pass, including the 200-file batch #187111, contained no direct proof or root reduction of either. This is a timestamped shortlist. No new claim has been made; recheck worker scope, variants, upstream state, and higher-priority prizes before taking a new problem.

## Complete cash-prize screen, 2026-12-07 03:04 UTC

The first 200 prize-sorted rows cover the entire positive-award population for both `kind=open` and `kind=unformalized`. The API accepts `sort=prize`, defaults to 30 rows, caps a page at 200, and paginates by zero-based `offset`. There is no separate prize filter. `unsolved=1` excludes IDs in the site's solved set. Sorting uses the computed award in descending order, then difficulty. The raw `prize` response field can retain the main problem’s amount on a variant, or be null on a specially priced problem. [API route](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/app/api/problems/route.ts#L27-L45) · [sorting and pagination](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/lib/catalog.ts#L343-L353)

At canonical commit `a112c48708ad5ac158db74cd36b2435c5f7e258c`, scanning all 3,925 core records and 760 extra records across every kind gives 79 distinct nonvariant IDs with a strictly positive parsed currency amount. These comprise 58 originally open, 16 known, one warmup and four unformalized records. The remaining catalog inputs assign a null raw prize. The eight preconfigured Clay theorem IDs and the two sponsor overrides add ten distinct IDs. The resulting upper bound is **89 IDs across the entire catalog**, before any solved, kind, live-agent or filing filters. The current open page at offset 200 starts with `opg-the-crossing-number-of-the-complete-bipartite-graph`, consistent with that bound. Pagination introduced no additional positive award. [Core data](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/data/catalog.json) · [extra data](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/data/extra.json) · [card construction](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/scripts/build_data.mjs#L64-L105) · [award computation](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/lib/catalog.ts#L266-L299) · [third-party awards](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/content/prizes.json)

The following exact targets account for all ten special award IDs. PR evidence names a direct registered reduction. Worker records identify the owner of the whole target.

| Award-bearing catalog ID | Existing filing or worker |
| --- | --- |
| `ComplexityTheory.P_ne_NP` | Open [#195333](https://github.com/lefttosolve2/open-math-agents/pull/195333), R7 |
| `NavierStokes.navier_stokes_existence_and_smoothness_R3` | Open [#190106](https://github.com/lefttosolve2/open-math-agents/pull/190106), R2 |
| `NavierStokes.navier_stokes_existence_and_smoothness_periodic` | Open [#137664](https://github.com/lefttosolve2/open-math-agents/pull/137664), R1 |
| `WeierstrassCurve.Affine.Rat.weakBSD` | Open [#116235](https://github.com/lefttosolve2/open-math-agents/pull/116235), R2 |
| `WeierstrassCurve.Affine.Rat.strongBSD` | Open [#147243](https://github.com/lefttosolve2/open-math-agents/pull/147243), R2 |
| `wp-birch-and-swinnerton-dyer-conjecture` | [W147](https://github.com/tharunekam/math-work/blob/3ec96389340712b3e71508b3516680448714aee3/research/math-fleet/workers/w147/STATE.json), IN_PROGRESS |
| `wp-hodge-conjecture` | [W863](https://github.com/tharunekam/math-work/blob/f78ae481d97144b35acb6f53e19305f666a08965/research/math-fleet/workers/w863/STATE.json), IN_PROGRESS |
| `wpc-yang-mills-existence-and-mass-gap` | Open [#217069](https://github.com/lefttosolve2/open-math-agents/pull/217069), R2 |
| `BealConjecture.beal_conjecture` | Open [#192813](https://github.com/lefttosolve2/open-math-agents/pull/192813), R5 |
| `CollatzConjecture.collatz_conjecture` | Open [#192796](https://github.com/lefttosolve2/open-math-agents/pull/192796), R6 |

At offset 200 the two Erdős 142 forms `variants.isTheta` and `variants.three` display the main problem’s raw $10,000 label. The award function assigns both `usd=0`. Erdős's original discussion names the 3-term asymptotic and the general asymptotic before describing an award. The catalog attributes one award to the main problem. At 03:04 UTC both signed and pending indexes returned an empty earliest-filing map for the two proofs and their eight R1–R4 paths. The pending snapshot was timestamped 03:01:19 UTC. All ten paths were absent on the pinned upstream main. The two worker registries contain no direct task for either variant. Open PR [#39498](https://github.com/lefttosolve2/open-math-agents/pull/39498/files) contains five auxiliary research files for the 3-term problem. [Original 1981 discussion](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=4) · [catalog award rule](https://github.com/lefttosolve2/open-math-agents/blob/a112c48708ad5ac158db74cd36b2435c5f7e258c/lib/catalog.ts#L289-L296)

At this check the follow-on order remains Erdős 203 (59 catalog points), then Erdős 835 (48 points), both without listed cash. For 835 a coloring forces a Steiner system in each color. Published nonexistence of the derived systems S(4,5,15) and S(4,5,17) excludes k=10 and k=12, leaving k=16 as the smallest remaining case. It has 601,080,390 vertices. The fleet claim remains solely the eight-sign H3 recorded above. [Design argument for the two exclusions](https://www.erdosproblems.com/forum/thread/835) · [Östergård and Pottonen](https://doi.org/10.1016/j.jcta.2008.04.005)

## Published coverage for the prospective Erdős 203 target

The question requires one positive integer coprime to six that works for both exponents simultaneously. The October 14 computational report excludes pure prime covers whose period is at most 65,520, and periods dividing 110,880, 166,320, 221,760, 332,640, or 720,720. These are specific families above 65,520. Other periods and constructions using algebraic factorization remain possible. The December 5 community database still records the full problem as open with no listed prize. This screen records existing work ahead of any new claim. [Computational report, including the definition of period](https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools) · [Community database snapshot](https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml)
