# Periodic visible eastern observations force black cells arbitrarily far west

Prescribe a center clock `c(t)` and an initial eastern half on sites `1,2,...`. Forward Rule 30 evolution on those sites gives `e(t)`, the bit at site 1. Define the visible observation `o(t)=c(t) OR e(t)`. At white-center ticks it records the eastern neighbor, and at black-center ticks its value is fixed. The initial western half is then determined by the full traces `c,e`. Write `x_j(t)` for this two-sided extension. The inverse formula used recursively for `j=0,−1,−2,...` is

    x_(j−1)(t) = x_j(t+1) XOR (x_j(t) OR x_(j+1)(t)).

It constructs each full column to the west and makes the Rule 30 update hold at every site. In the first step it gives `x_(−1)(t)=c(t+1) XOR o(t)`. All subsequent steps use only already determined western columns. Hence, to recover `x_(−d)(t)`, it suffices to know `c(t),...,c(t+d)` and `o(t),...,o(t+d−1)`. At `d=0` the second list is empty.

Assume both `c` and `o` are periodic with common positive period `Q` from time `H`. For a center word of period `p` starting at the restart, an eventual cycle of length `m` of the tuples of eastern observations at its white phases suffices. After the tuple cycle begins, taking `Q=mp` matches every tick, including the intervening black phases. If only the concatenated visible bits have eventual period `m`, the same tick period works: when there are `k>0` white phases per clock period, shifting by `mp` advances the visible stream by `mk` places. Choose `H` after its transient. With no white phases, `o` is constantly one.

## One horizon for all nonempty fillings with a specified range of left edges

Let the initial leftmost black site `L` lie in the integer interval `[−W,b]`, with `W≥0`. The remaining western bits and the right tail can be arbitrary. Set

    U = max(H+Q, b),    T = U−Q,    D = 2U+W.

Here `H,Q,U,T,D` are measured in ticks from the restart, and `b` is a site coordinate in the same lattice units. Because `H+Q≥1`, `U` is a positive integer even if `b<0`. We have `T≥H`, `T<U`, and `L≤U`. At every age `v` the leftmost black site is exactly `L−v`. This follows immediately by induction from the update at the first white site just west of that black site. Put `d=U−L`. At times `T` and `U` the cells at `−d=L−U` are respectively white and black.

Therefore the two traces cannot satisfy **both** of these equalities:

- Center bits agree at ages `T+h,U+h` for every `0≤h≤d`.
- Visible OR observations agree at ages `T+h,U+h` for every `0≤h<d`.

The decoder at depth `d` would otherwise give identical bits. Since `d≤U+W`, the common horizon `D` suffices for **every** allowed `L`. The latest required center sample is at most `D` inclusive, and the latest required OR observation is at most `D−1` inclusive. If the proposed clock and masked output are `Q`-periodic throughout this finite range, at least one center or visible observation of every such nonzero filling fails by that horizon. With the prescribed true eastern restart fixed, the eastern evolution agrees as long as the center does, so the first discrepancy with the prescription can be attributed to the center by age `D`.

For a direct finite check, the 255 nonempty subsets of sites `−4,...,3`, with every other bit white, satisfied the observation bound in all 11,772 admissible combinations of `H∈{0,1,2}`, `Q∈{1,2,3,4}`, and `b∈{−2,0,2,5}` with `L≤b`. Some cases require the final center sample. Starting from black sites `−2,0` and taking `T=0,U=1,d=3`, the two center words are `1111` and `1110`, while both OR words are `111`.

## Bounded gaps in the inferred initial west row

Suppose the inferred initial row contains a known black cell at site `b`. For every `W≥max(0,−b)` the west depths

    W+1, W+2, ..., W+2U

include a black cell. In particular the inferred west tail has infinitely many black cells, and every sufficiently deep block of `2U` consecutive western sites contains one.

To see this, assume that whole block is white and retain the inferred row on every site `j≥−D`, extending it by white farther west. The retained black anchor makes this truncated row nonempty. Its leftmost black site lies in `[−W,b]`, since all depths strictly above `W` through `D=W+2U` were white and every deeper site was erased. A center cell through age `D` has its backward cone entirely in `[−D,∞)`. A site-1 cell through age `D−1` does too. Thus the truncated evolution agrees with all center and masked observations needed for the uniform finite contradiction. The bound holds for each `W` with the same `U`.

The only silent zero extension occurs when the prescribed clock is identically white and every site of the initial east is white. The driven east then remains white and the decoder gives only white western cells. In every other case there is a black anchor: the initial center or east supplies one when either contains black, or the finite backward cone of the first prescribed black center tick supplies one in the reconstructed initial row. This also handles a prescribed transient before an eventual cycle of white observations.

For an identically white prescribed clock and a nonempty initial east, let `b≥1` be its first black site. The first black eastern site moves left by one each tick until age `b−1`, when site 1 first becomes black. With this clock its own update is `e(t+1)=e(t) OR x₂(t)`, so it remains black forever. From age `b−1` the inverse recursion consequently yields `x_(−d)(t)=1` exactly at odd depths for every `t≥b−1`. A driver with no black tick can therefore still force an infinite western black tail. The genuinely silent instance also needs the empty initial east.

## Relation to previous results and the open problem

The qualitative obstruction follows directly from Jen. If `c,o` are eventually periodic, so is `x_(−1)(t)=c(t+1) XOR o(t)`, giving two adjacent periodic columns. This is impossible in a nonzero row bounded on the left. The finite left-edge argument above spells out the mask, the exact trace endpoints and one horizon uniform over possible west fillings.

The sponsor kit already formalizes the arbitrary-period masked implication directly. In `Rule30CoupledEmptyRight.lean`, `not_coupled_of_right_masked_periodic` rules out every left-finite compatible filling when the driver has at least one black tick, and `lc_infinite_of_right_masked_periodic` gives reconstructed black bits beyond every depth. The same file's `survival_bounded_of_lc_black` bounds the first clock failure of any compatible eastern restart that has a white bit at a known reconstructed black depth. The explicit interval horizon and bounded-gap truncation above quantify this argument using an initial black anchor, which can lie to the right even for an identically white driver.

Previously published project material also treats quantitative bounds. Ghywel's **Theorems A and A′** give finite two-column collision horizons using the initial left edge. **Theorem B** gives the sharper white-run bound `2P−2` for `P≥2` when both columns are periodic from time zero and the first column is black at some time. The last hypothesis matters in distinguishing the silent case. The project also treats a visible word at the alternating wall by normalizing the masked observations. The present truncation argument is an application of these ideas to a common eventual clock and an interval of unknown west edges. It establishes no priority claim. W21's quantitative vocabulary theorem gives a stronger obstruction than eventual cyclicity for a singleton center.

- [Jen theorem and formal sponsor inventory](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md)
- [Sponsor kit, general masked exclusion, infinite support and finite survival](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30CoupledEmptyRight.lean)
- [Theorem A′, exact Lean source](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/lean/TheoremAprime.lean)
- [Theorem B, including its nonzero hypothesis](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/lean/TheoremB.lean)
- [Alternating-wall visible words and finite white-run bounds](https://github.com/ghywel/placego/blob/main/PERIOD-TWO.md)
- [Sponsor submission index, including the alternating-wall absorption route for ultimately periodic driven output](https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions)
- [W21's all-period masked-window result](https://github.com/tharunekam/math-work/blob/c2aa1ae5b1add44683b22d4778ce7c4b352fda50/research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/forward/VISIBLE-EPOCH-COMPLEXITY.md)

The missing hypothesis for an unconditional Rule 30 solution is eventual cyclicity, or another sufficiently long recurrence, of the visible trace produced by the actual finite eastern restart under the proposed periodic clock. A periodic input to that half-line evolution does not by itself give a periodic visible output. No uniform proof of that implication is supplied here.
