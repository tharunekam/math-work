# A sharp finite obstruction for a periodically driven Rule 30 eastern half

For the singleton row at age 7, the proposed center pattern `01` can last at most through age 16, even if all seven western cells inside the light cone are freely reassigned. One reassignment attains age 16. The genuine western row first disagrees at age 9. W21 used the same eastern input and obtained age 350 from a western vocabulary count. The shorter horizon here follows from reconstructing the western initial bits that each extra center observation requires.

## Exact finite criterion

Restart time at zero. Let the eastern initial cells at coordinates \(1,2,\ldots\) be fixed. Let \(b_0,\ldots,b_K\) be a prescribed center word, with \(b_0\) equal to the given initial center. Drive the positive half by these bits. Thus site 1 uses the supplied \(b_s\) as its left input when producing its value at time \(s+1\). For a western depth \(d\), define spatial column traces \(u_d(s)\) by

\[
u_{-1}(s)=x^{\mathrm{driven}}(s,1),\quad u_0(s)=b_s,\qquad
u_{d+1}(s)=u_d(s+1)\mathbin{\mathrm{xor}}(u_d(s)\lor u_{d-1}(s)).
\]

Positive \(d\) labels site \(-d\). Each recovered bit \(u_d(0)\) uses the center word through time \(d\) and, for \(d>0\), the first eastern site through time \(d-1\). At black-center phases, the OR term is one, so the value at eastern site 1 at that phase cannot affect this first reconstruction step.

**Finite prefix lemma.** Any initial row having the specified eastern half produces the center word through time \(K\) if and only if its bits at depths \(0,\ldots,K\) agree with \(u_d(0)\). Necessity follows by rewriting the Rule 30 update at each successive western site. For sufficiency, assign those recovered initial bits. At time zero all prescribed columns agree on the triangle \(s+d\le K\). Induct on time. Each next western value with \((s+1)+d\le K\) uses three already matching inputs, since its leftmost dependency has depth \(d+1\) at time \(s\). At the center, the right input agrees with the driven east by the same forward induction, since its entire initial eastern half agrees. The defining recurrence rearranges to the forward update and supplies the prescribed next bit. Sites farther west lie outside this cone. This proves the equivalence and applies to arbitrary finite words.

**West-support criterion.** Suppose the initial western sites strictly beyond depth \(T\) must be zero, and depths \(1,\ldots,T\) can be chosen freely. A length-\(K+1\) center word is realizable if and only if every \(u_d(0)\) with \(T<d\le K\) is zero. Necessity follows from the lemma. Sufficiency assigns the available \(\min(T,K)\) western bits to their recovered values and fills the remaining initial western cells with zeros. Therefore the first recovered one at depth \(d>T\) is the *earliest failing center offset over all possible fillings* in the following sense: every filling fails by offset \(d\), and some filling first fails at offset \(d\). With all initial western bits already specified, the first differing depth is exactly the first failing offset of that fixed initial row.

There is also an exact counting consequence. For fixed initial center, east, support bound \(T\), and horizon \(K\), exactly \(2^{\min(T,K)}\) of the \(2^K\) candidate strings \(b_1,\ldots,b_K\) are attainable. Each choice of the first \(\min(T,K)\) western bits gives a distinct trace by the lemma. If \(K<T\), the other bits have no effect on this horizon.

## The restart at age 7

The actual initial east has black sites \(2,3,4,5,6,7\). Its center is white. The driven reconstruction for `01` yields the following bits in order of increasing depth.

| Depth | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Required | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 0 | 1 |
| Actual at age 7 | 0 | 1 | 1 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 |

Depth 2 gives the actual first failure at age \(7+2=9\). Depth 10 gives the first west-support failure at age \(7+10=17\). Choosing western black sites \(-1,-3,-5,-7\) realizes all ten center symbols at ages 7 through 16. A separate simulator enumerated all 128 possible western fillings and confirmed that 17 is the latest possible age of first failure.

## Bounded period sweep

The script tested every pair \(0\le T\le64\), \(1\le p\le32\). A proposed word consists of the actual \(p\) center bits beginning at time \(T\), repeated indefinitely. The witness routine takes only the row at \(T\) and that word, then increases its reconstruction horizon until an exterior one is found or the cap of 256 is reached. The experiment checks the first discrepancy against a separately computed forward singleton trace.

All 2,080 candidates produced an exterior one. The largest observed excess of its depth above \(T\) was 33, attained at \((T,p)=(1,25)\) and \((2,30)\). In 561 cases the actual first discrepancy occurred at the same time as the optimal west-support obstruction. The script also compared the support criterion with a coordinate-set forward simulator for all possible western fillings at \(0\le T\le4\), for all words with the correct first bit at \(1\le p\le4\), through offset 18. All 75 candidate settings agreed. The numerical bound 33 concerns these 2,080 cases. The unbounded conjecture requires an argument that handles every onset and period. Finding an exterior one for every candidate would suffice, because the singleton's initial western support at age \(T\) lies within depth \(T\).

Run from the experiment directory with Python 3.10 or later:

```sh
python3 exterior_obstruction.py --output results.json
```

The result file reports every pair in the order `[T,p,actual_discrepancy_offset,first_exterior_one_depth]` and includes the digest of the source. It uses exact integer Rule 30 updates and no external packages. The finite lemma above is a mathematical derivation. The age-17 certificate now has a [passing Lean 4.33.1 kernel receipt](https://github.com/tharunekam/math-work/actions/runs/47439814238). The 2,080-case sweep is exact Python computation and is separate from that Lean certificate.

## Relationship to prior work

W21's fixed-pair reconstruction and finite eastern-history freedom supply the left-permutive mechanism. W21's visible-epoch sample used a separate complexity certificate. This experiment applies the reconstruction to a *single candidate and fixed eastern slice* and computes the longest possible agreement when every western bit inside a finite support interval may change. The claim of added work concerns the support-only optimality calculation, its exact counting corollary, the age-17 certificate, and the finite data.

- [W21 visible-epoch analysis](https://github.com/tharunekam/math-work/blob/3580ec1e53cf619923616c501c2a1db1d708020a/research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/forward/VISIBLE-EPOCH-COMPLEXITY.md)
- [W21 visible-epoch computation](https://github.com/tharunekam/math-work/blob/3580ec1e53cf619923616c501c2a1db1d708020a/research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/forward/check_visible_epoch_sample.py)
- [W21 finite eastern-history and support calculations](https://github.com/tharunekam/math-work/blob/3580ec1e53cf619923616c501c2a1db1d708020a/research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/forward/FINITE-EAST-HISTORY-OBSTRUCTION.md)
- [Sponsor's neighboring-column reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30ClockNearSquares.lean)

The sponsor also treats the period-two sideways decoder directly in
[Rule30PeriodTwoSideways.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean).
In particular, its `exact_death_center` and `truncation_death` theorems already give abstract first-mismatch and truncation results. The age-17 calculation is a concrete sharp instance with an explicitly enumerated set of starting rows, not a claim that the inversion principle or period-two death-time theorem was first obtained here.

[Rule30CoupledEmptyRight.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30CoupledEmptyRight.lean)
already proves abstract first-disagreement and finite-survival results for general clocks and right halves, and nonsilent masked-periodicity exclusion. Our contribution here is a canonical FC integration, the concrete sharp certificate, and its kernel audit. We do not claim discovery of the general left-inversion or survival mechanism. In particular, periodic clocks do not come with a known eventual-periodicity theorem for their masked east observations from arbitrary compact input.
