# Rule 30 center: current proof obligation

Exact target: `Rule30.centerColumn_not_eventually_periodic` in Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The official upstream proof file
would be `proofs/Rule30.centerColumn_not_eventually_periodic.lean`. This run is
research. No official root submission, prize application, or acceptance exists.

## What an inverse certificate would need to show

Fix an onset N and a positive proposed period p. At age N take the **actual**
eastern initial row and the first p actual center values. Repeat those p values
as a boundary clock and evolve the positive half from that row without reading
the actual center after the sample. Write c(t) for the proposed clock and e(t)
for site +1 of this independent evolution, with t measured from N.

Let u(0,t)=c(t) and u(-1,t)=e(t), where positive depths label sites west
of the center. Define

    u(d+1,t) = u(d,t+1) XOR (u(d,t) OR u(d-1,t)).

A center prefix through elapsed time K is compatible with the actual initial row
if and only if u(d,0) is its actual cell at site -d for every d≤K. The update
can be inverted in its left input; each decoded layer shortens the usable time
interval by one. Equivalently, if all shorter samples agree, the newest center
bit changes the new decoded bit by exactly the same XOR. There is no assumption
that the right half is itself periodic.

The original universal task is therefore: **for every p>0 and N, exhibit one
depth d at which this decoded bit differs from the true starting row.**
A black inferred bit with d>N suffices, since the original singleton cannot
have reached that far west by age N. This exterior-only witness is a sufficient
condition; do not replace the original theorem by an unsupported necessity
that every failed clock must eventually exhibit an exterior black bit.
`Rule30RootCriterion.lean` states the equivalence using the literal upstream
type. Audited names are counted only when their checker receipt passes.

## What to use and what not to repeat

* The corrected canonical decoder and the driven-east converse connect the
  prefix test to the pinned upstream state. The finite-age deadlines compare
  snapshots using the later row's black left edge and the earlier white
  exterior. These yield obstructions but do not produce a mismatch for
  every p,N. No original theorem is used as an axiom.
* For onset 7 and word 01, the first forced black bit outside depth 7 is at
  depth 10 (age 17). Even allowing every western site inside the cone to
  change, the bound is sharp. Mask 85 realizes agreement through age 16.
  The actual row first fails at age 9. The sponsor already proved abstract
  first-mismatch and truncation results for period two in
  [Rule30PeriodTwoSideways](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean). Reproduction and independent checks
  are in `experiment/`.
* The 2,080-case grid tested 0≤N≤64 and 1≤p≤32. Every case had an exterior
  witness by N+33. Do not conjecture an absolute offset for all p from this:
  the candidate agrees with the first p actual center samples by construction.
  For N=0 its first mismatch cannot be earlier than p, however large p is.
* The constant-black clock gives an alternating inferred west independent of
  the eastern input. Its first exterior even depth is a sharp bound **when
  western cells can be freely reassigned**. For the true singleton, Wolfram's
  existing [Rule30CenterRuns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean)
  and [black-run erosion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30BlackRunErosion.lean)
  already prove stronger bounds. Treat this case as validation.
* The initial run accepted the five original eastern-cone and three two-block
  gate declarations and rejected two decoder rewrites. Its real receipt
  and all three modules' stdout and stderr are in `verification/47437606270/`.
  [The second run](https://github.com/tharunekam/math-work/actions/runs/47438688778)
  is tied to `11e230f1cd499868ceef71098364328317b1cf83`. Seven modules
  passed and the age-17 source had a reserved-identifier error.
  [The final run](https://github.com/tharunekam/math-work/actions/runs/47439814238)
  checks `caa2ce10da4e49d40b98038b2ea810ed596aa4ef`; all 10 modules and
  all 35 listed declarations passed. No root proof was submitted;
  `root_iff_inverse_mismatch` proves both directions of the equivalence.

Use the research branch until there is a full proof. Only after a change that
closes the original quantifiers should the official checker be run on the
exact clean upstream proof file, as distinct from the research helper checker.

For the alternating clock the sponsor already proves that an eventually periodic
masked east trace forces an infinite inferred west under the appropriate input
hypotheses. The same file designates a finite-input case as open. No theorem
checked here makes every compact eastern input eventually periodic. An actual
singleton restart is a more specific input: it has a known western boundary
and a known right edge. Further research should exploit that specific ancestry
or find a different all-period argument, not assume the missing absorption result.

[Rule30CoupledEmptyRight.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30CoupledEmptyRight.lean)
already proves abstract first-disagreement and finite-survival results for general clocks and right halves, and nonsilent masked-periodicity exclusion. Our contribution here is a canonical FC integration, the concrete sharp certificate, and its kernel audit. We do not claim discovery of the general left-inversion or survival mechanism. In particular, periodic clocks do not come with a known eventual-periodicity theorem for their masked east observations from arbitrary compact input.

When testing periodicity of a forced right trace, do not require its period to
be the original clock's primitive period. In the sponsor's
[Rule30EtherFamilies](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30EtherFamilies.lean),
`CQ01_prefix31` gives a finite initial eastern input under an alternating
period-two wall whose observed bits alternate between successive white
phases. They repeat after four physical ticks, not two. This counterexample
rejects the common attempted shortcut; the existence of *some* eventual
period for every relevant right input is still missing.
