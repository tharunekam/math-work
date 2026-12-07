# Western temporal activity in Rule 30

Let F_z(a,n) count flips at site z in updates a through a+n−1. Let D_z(a,n) count rows in that interval with black cells at z−1 and z. The following finite results apply to every Rule 30 orbit on the integers.

* F_(z−3)(a,n) ≤ 3 F_z(a,n) + 4 and F_(z−6)(a,n) ≤ 5 F_z(a,n) + 8.
* D_(z−3)(a,n) ≤ 3 D_z(a,n) + 3 and D_(z−6)(a,n) ≤ 5 D_z(a,n) + 6.
* At every odd distance k≥1, F_(z−k)(a,n) ≤ (k+1) F_z(a,n+k) + 1.
* With b_z(t) the black indicator, F_z(a,n)+b_z(a) = 2 D_z(a,n)+b_z(a+n).

The fixed-distance proofs verify finite potential tables on all local updates and telescope the resulting inequalities. For the general odd-distance result, a pair of black cells at z−k−1 and z−k forces a flip at z during the next k+1 updates. A falling site cannot fall on consecutive updates, so at most (k+1)/2 falls can be assigned to one center flip. The reconstruction used in this argument is related to David Condrey's earlier description of constant center traces. [Condrey, arXiv:2609.09431](https://arxiv.org/abs/2609.09431)

On the actual singleton orbit, the two endpoint constants at distance three are attained. The six updates starting at time 666 have four flips at site −3 and zero at the center. The seven rows starting at time 68 have three black pairs ending at −3 and zero at the center. The Lean kernel computes the packed singleton rows from the distinguished one-cell seed and checks both counts.

Run `python3 check.py` with Lean 4.33.1 on PATH. The checker uses the standard library, verifies every source hash, invokes the kernel in dependency order, and compares every axiom audit against the recorded output. The singleton center density remains open.

## The later singleton endpoint

The full certificate derives the actual singleton row at time 54,703 from the previous verified rows. Across the next eight updates, the center has zero flips while sites −1, −3 and −6 have two, four and eight flips, respectively. One earlier twelve-row window starting at 30,198 has five adjacent-black pairs ending at site −6 and zero ending at the center. The larger time window is checked from the one-cell initial condition using generated intermediate natural-number literals. Every proposed literal has an equality proof checked by the kernel.

The extended modules also give the all-even distance flip estimate, monotonicity on odd western sites in a constant center cone, and at most one disagreement on its even western sites. Two explicit finite-support orbits attain the three flip endpoint bounds and the three static pair bounds simultaneously in their respective windows.

Run `python3 check.py --full` to regenerate and audit the entire extended chain. The additional proof modules, including generated sources, are bound to their exact SHA-256 hashes in `late-receipt.json`.

## Joint optimality at three sites

For every choice of nonnegative integer weights u, v and w on western distances 1, 3 and 6, the least universal coefficient multiplying the corresponding center count is 2u+3v+5w. This holds for both temporal flips and adjacent-black pairs. A single spatial-period-155, temporal-period-10 orbit realizes the three leading ratios simultaneously. The respective least additive errors are 2u+4v+8w and u+3v+6w. The two finite seeds realize them with zero center count, so increasing the leading coefficient cannot lower those errors.

The full checker includes the periodic orbit and all four optimality theorems. Through the joint optimality result the recorded total is 52 axiom audits in 25 modules.

## A sharp eastern settling time

The Wolfram Institute’s Rule 30 Prize Kit already proves the nine-black settling bound and its iteration to an alternating prefix of length 2j after 9j black ticks, in `nine_black` and `black_shield`. Its `eight_black_not_enough` gives a finite boundary counterexample. Logan Hallee also gives the wall argument in *Wide Wall*. This package checks a decreasing-height proof and exhibits the full nine-tick delay in the actual orbit of the single black seed. [Rule 30 Prize Kit](<https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean#L113-L170>) · [Wide Wall](<https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Columns/WideWall.md>)

Nine consecutive black values at a site force its next two eastern neighbors to be white and black on the following row. The actual single-black initial seed attains this delay. The center is black on rows 8467 through 8475, and the pair at sites 1 and 2 first reaches the settled state on row 8476 within that run. The proof computes from the previously certified singleton row at time 8192. Holding the center black through time t also produces an alternating eastern prefix, with each additional pair settled within nine more ticks.

Western reconstruction determines the cell at distance d from d+1 center bits and d bits of the first eastern trace. During a white center run the first black on the east advances to the immediate neighbor and stays there while the center remains white. Two-site black counts obey B_z ≤ B_(z−2)+R_z+2 and B_(z−2) ≤ B_z+3R_z+2, where R_z counts center rises in the corresponding updates. For every even western distance, the new theorems also bound the two directions of disagreement in terms of center falls and rises in an explicitly extended interval. These finite statements apply to every Rule 30 orbit. The registered singleton center density remains open.

The full replay now verifies 31 modules and 68 axiom audits, including the 16 new audits for counting, settling, reconstruction and the singleton witness. Run `python3 check.py --full` with Lean 4.33.1 on PATH.

## Isolated black pulses and the checkerboard perturbation

Three Lean modules verify the nine-cell state map, a 31-tick reset to a five-cell checker prefix, and the complete two-hit response at eastern distance two. The finite state machine allows either external bit on every tick. This gives an exact statement for every Rule 30 orbit satisfying the stated local conditions. The four `#print axioms` checks and the exact source digests are in `late-receipt.json`.

A separate mathematical argument studies the autonomous orbit formed by changing one cell of the stationary checkerboard. An eight-state fringe calculation yields indefinite doubling of record periods and at least $(N/2)\log_2 N-O(N)$ accumulated cell differences by time $N$. The sources under `checker-pulse/` give the derivation, primary literature and executable finite checks. The checkerboard background differs from the prize's isolated black cell on an all-white background. The registered center-frequency theorem remains open.

```sh
python3 check.py --full
node checker-pulse/check-isolated-pulse.mjs
node checker-pulse/check-isolated-pulse-templates.mjs
node checker-pulse/check-pulse-fringe.mjs
node checker-pulse/check-pulse-records.mjs
```

## Spatial periods of the autonomous checkerboard pulse

Start Rule 30 on the full integer line with the alternating checkerboard, black on odd sites, and flip the single even site at zero. At lag i behind the light front, let T(j,i) be the discrepancy from the undisturbed checkerboard at site j and time j+i. For **every** positive spatial shift P there is a single fixed lag i for which T(j+P,i) differs from T(j,i) at arbitrarily large j. For P=16+4m one can choose i≤9+3m. In the other direction the first i+1 diagonals have explicit dyadic periods. Each individual diagonal is periodic.

The seven modules from `PulseFringe` through `PulseSingleDefect` and `PulseRecordCounts` check the 128 edge cases, propagate the leading-bit invariant to all reconstructed blocks, and identify the recurrent differences in the actual single-defect orbit. Their 32 axiom audits passed under the pinned compiler. The written counting argument gives at least (23/40) N log₂N − O(N) changed spacetime cells through time N. The remaining counting deductions are described in `checker-pulse/DAMAGE-TWENTY-THREE-FORTIETHS.md`. The 29 computed record lags and the complete modular recurrence are in `checker-pulse/DEEP-RECORDS.md`.

## Exact finite influence of short gaps

For any finite time window of a genuine Rule 30 orbit, let B count black observations at a center and A those two sites east. If E_j counts consecutive black-center observations at most j ticks apart, then

```
2B − min(3E_8,4E_7) − 5 ≤ A ≤ 2B + 6E_17 + 12.
```

All three inequalities hold on arbitrary initial data. Finite-support examples attain the additive constants with E_j=0. The additional 21 modules include the clock semantics, all 71,680 finite transitions, full-orbit transfer, and the three sharp examples. `check.py --full` regenerates the exact certificate modules and checks every SHA-256 and axiom receipt. The two Python replays below independently evaluate the truth table on all transitions and the explicit finite witnesses.

```sh
python3 checker-pulse/verify-gap-potentials.py
python3 checker-pulse/verify-gap-seeds.py
node checker-pulse/check-record-neighbors.mjs
```

## Short returns in the single-seed spacetime triangle

The full replay includes seven modules on temporal returns in a growing spatial window. For every occupied center, a square of side 2·3ᵏ−1 contains at least 4ᵏ black observations. The resulting lower fractions for observations that follow a black at the same site within eight and seven ticks tend uniformly to 1/3 and 1/4. The same lower fractions hold across the genuine single-seed spacetime triangle. See [the finite bounds and scope](SPATIAL-SHORT-RETURNS.md).

Two further modules prove an exact one-step spatial count identity and a sharp three-tick return bound. At least half of every full singleton row from age three onward has visited the same black coordinate within the preceding three ticks, among its black sites. The companion finite computation determines sharp row fractions for horizons one through nine. [Proofs, witnesses and replay instructions](ROW-RETURNS.md).

A long white history also constrains the positions where black cells can reappear on a given terminal row. At most two arrivals can lie in any interval of ⌊h/6⌋+1 sites when an arrival follows h consecutive white ticks. In the full singleton row at age T, at most 24m black sites lack a predecessor in the last ⌊T/m⌋ ticks. [Spatial separation and the growing-horizon consequence](WHITE-WALL-SPACING.md).
