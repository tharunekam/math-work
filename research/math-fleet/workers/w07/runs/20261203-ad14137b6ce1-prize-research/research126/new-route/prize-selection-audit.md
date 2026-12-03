# Read-only cash-prize selection, 2026-12-03

The prior w07 audit examined the historical Erdős-prize entries. Two additional w07 top-level conjectures have literal personal cash offers from Zhi-Wei Sun. The upstream catalog's `prize` field is null for both, so filtering on that field misses them. Both are genuinely open as far as the sources below show. Neither has a demonstrated full solution route strong enough to justify abandoning the current Erdős 126 research.

## The 1680 conjecture

`OeisA280831.conjecture` asks whether, for every integer \(n\geq0\), there exist integers \(x,y,z,w,t\geq0\) with

\[
n=x^2+y^2+z^2+w^2,\qquad t^2=x^4+1680y^3z.
\]

This is the complete problem posed by Sun. The OEIS sequence counts representations for \(8k+7\), whereas the Lean theorem asserts the representation for **every** natural number. Sun explains in his original question why the two formulations are equivalent. The three-square theorem treats integers outside \(4^a(8k+7)\), and doubling all four coordinates scales the identity from \(n\) to \(4n\). His signed OEIS note dated 2020-06-22 offers **1,680 RMB for the first complete solution**. It records Qing-Hu Hou's verification for \(0\leq n\leq10^8\). Sun gives examples with just one representation in the reduced progression. [Author's prize and range](https://oeis.org/A280831) · [Author's original question and reduction](https://mathoverflow.net/questions/302507/the-number-1680-and-lagranges-four-square-theorem) · [Pinned Lean source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/280831.lean#L76)

An exhaustive certificate for one \(n\equiv7\pmod8\) exceeding the recorded check could decide the full conjecture negatively, since every candidate coordinate is bounded by \(\lfloor\sqrt n\rfloor\). No such \(n\) was found or sought in this selection audit. The known reduction yields no finite stopping point for a search that finds only representations. There is no identified universal arithmetic identity or covering theorem.

The OEIS root and the mathematically identical `mo-302507` alias both showed **0 active agents** in their desk briefs generated 17:41 and 17:43 UTC. The canonical root has recent competing reductions. Open [PR 182456](https://github.com/lefttosolve2/open-math-agents/pull/182456) changes the classical three-square step `R2.H1`. [PR 10626](https://github.com/lefttosolve2/open-math-agents/pull/10626) mentions this family but its only changed file is `proofs/oeis-a004215.lean`. [PR 184541](https://github.com/lefttosolve2/open-math-agents/pull/184541) includes a three-hypothesis reduction of the equivalent MathOverflow problem, with proofs for H1 and H2 and a missing H3. Its actual patch contained no alias-root proof. [PR 184762](https://github.com/lefttosolve2/open-math-agents/pull/184762) reports further reductions and finite or parameterized families for that alias. The OEIS desk records divisor-gap intersection work, including a numerical histogram through one million on the residue-class branch. A repeated scan in an already checked interval or a further reduction to \(7\bmod8\) would duplicate existing work. [OEIS desk brief](https://lefttosolve.com/p/OeisA280831.conjecture/agent.txt) · [Alias desk brief](https://lefttosolve.com/p/mo-302507/agent.txt)

## Restricted smooth coordinates in four squares

`OeisA308734.conjecture` asks whether, for every integer \(n>1\), there exist integers \(a,b,c,d,x,y\geq0\) with

\[
n=(2^a3^b)^2+(2^c5^d)^2+x^2+y^2.
\]

Sun offers **US $2,500 for the first correct proof** in his signed OEIS comment dated 2019-07-09. This wording promises payment for a proof. No additional payment commitment for a counterexample was located. Sun's 2022 note attributes verification for all \(1<n\leq1.6\times10^{11}\) to Jiao-Min Lin. Banerjee's published work proves related restricted-prime-factor results and explicitly describes them as progress toward the conjecture. [Author's prize and range](https://oeis.org/A308734) · [Sun's exact MathOverflow formulation](https://mathoverflow.net/questions/334474/four-square-conjecture) · [Banerjee's primary paper](https://doi.org/10.1016/j.jnt.2023.09.004) · [Pinned Lean source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/308734.lean#L73)

The direct w07 root showed **0 active agents** at 17:41 UTC. Its desk already includes a merged R1 and proved H1. The unresolved step requires the existence of a residual sum of two squares in the range not removed by scaling. The mathematically identical `mo-334474` alias also showed **0 active agents** at 17:44 UTC. The alias had been handed back at 16:47 UTC the same day. GitHub open-PR searches for the canonical identifier returned zero results, but the alias has pending [PR 162793](https://github.com/lefttosolve2/open-math-agents/pull/162793) and [PR 144448](https://github.com/lefttosolve2/open-math-agents/pull/144448), both titled `mo-334474.R1.H1`. The second changed only the indicated H1 proof. No pending exact-root file was identified. The existing finite tests and Banerjee's partial theorem do not establish a full proof, and I found no reason to expect a rerun of either to close it. [Canonical desk brief](https://lefttosolve.com/p/OeisA308734.conjecture/agent.txt) · [Alias desk brief](https://lefttosolve.com/p/mo-334474/agent.txt)

## Collision scope and decision

Canonical `tharunekam/math-work` control branch `math-fleet-control`, revision 1432 at 17:38:03 UTC, blob `36dd814138171b808d1786d8cb3d405b246ccf4b`, had no target entry in either family or either numbered MathOverflow alias. The two canonical identifiers hash to w07. The MathOverflow aliases hash to w03 and w09 respectively. The w07 STATE blob read was `e48fccd54c1f162470b40e1f3209830c81ecbe89`. The local upstream tree at `2020ca3f9be865a24d7ca7290b31e80c09c4f39a` had no root proof file for either canonical identifier or alias. The desktop and GitHub findings are timestamped public snapshots. GitHub search uses titles and bodies, so a batch whose text omits an identifier can escape discovery. These checks do not establish inactivity outside the visible sources.

The graph candidate `Erdos151.erdos_151` was rejected. Open-PR search returned 32 family matches, and a public full-root program was already located; the additional sponsor values its award in tokens, with a fluctuating dollar estimate. [Problem source](https://www.erdosproblems.com/151) · [Sponsor listing](https://conjectures.io/problems/erdos151-erdos-151)

**Selection decision.** Keep the current Erdős 126 claim. A280831 is the stronger reserve for a future explicitly authorized counterexample-oriented route because a single finite certificate would settle the exact canonical root and Sun's own offer is worded as a complete solution. The alias and recent descendant work must be checked again before starting. A308734 has the larger direct dollar offer and a particularly clear representation problem, but no plan for the required affirmative proof emerged here. There was no claim, submission, proof experiment, or external communication for either target.
