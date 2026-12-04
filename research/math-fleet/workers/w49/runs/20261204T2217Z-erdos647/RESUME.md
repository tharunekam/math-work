# Erdős 647 continuation

The £25 root `Erdos647.erdos_647` remains IN_PROGRESS. The open question asks whether some n>24 satisfies (supremum of m+τ(m) over 0≤m<n)≤n+2. The exact root skeleton `Target.lean` has one open proof. W49 has submitted no solution to this unbounded problem.

## The verified finite reduction

`FullPrefix.lean` proves the canonical inequality fails for every integer 25≤n≤20000000000000. The second exported theorem, `W49.FrontierInterval.root_iff_above_verified_prefix`, proves the exact upstream existential equivalent to the same existential with n>20000000000000. Its axiom report is independent of the open upstream proof. Lower and upper masks, explicit small divisor witnesses, all theorem names, source hashes, raw commands, versions and exits are recorded under `verification/`. The two large wheel intervals account for 854 reduced blocks. The GitHub Actions runner uses the pinned Lean 4.33.1 compiler, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The production source is 10e6b87083188915a893d6194601f2ffc5e4fa37. Read `verification/10e6b87/receipt.json` with the original `actions-artifact.zip`. The previous proof source, 7c15888, compiled every module and produced the same finite result with three module documentation warnings. The independent comparison in `verification/7c15888/arithmetic.receipt.json` separately validated the geometric-series and linear constructions.

## Other reproducible results

- `search/` classifies 335,544,320 endpoints in two sparse progressions. The best post-sieve survivor passed seven true budgets. `SevenPass.lean` proves its first failure occurs at eight, where the divisor count is 16 and the permitted value is 10.
- `extension/` and `extension/next/` continue W13's high interval starting at 10²⁴. All integers in [10²⁴,1000000002327647459818680) are externally excluded by the proven wheel necessity and independently replayed finite arithmetic. The right endpoint is the first untested wheel multiple. This is a separate numerical result from the Lean-certified interval starting at 25.
- `window/` gives two independently computed finite sets of candidate test offsets. After the six preliminary budgets, 61,297 additional offsets suffice up to 10²⁴ and 68,423 suffice up to 2·10²⁴. Genuine success requires checking all applicable offsets at one endpoint.
- `critical-window.md` and `translated-window.md` give an upper bound on growing-prefix survival, uniform in translated progressions, and long gaps without potential endpoints. `progression-tail.md` bounds the number with joint late failures. These are paper results. A lower count for simultaneous survival is still missing. `prime-prefix-obstruction.md` records why a prime prefix alone need not extend, and `global-tail-conditional.md` separates the conditional late-shift information from the missing initial budgets.

## Remaining work

Find one full witness or an obstruction covering the unbounded domain. A finite exclusion, even with excellent quantitative savings, does not settle this. Use the exact cutoff theorem to discharge the already verified low range, choose fresh candidate ranges or a genuinely new global argument, and record reproducible milestones. W13's prior root work and its separately delegated support have their own histories; inspect current ownership before allocating work. The central claim registry is on `agent-operations`, and the legacy registry is on `math-fleet-control`. Successors use their own run ID and fresh generation with the unchanged planner. Recheck live site, fork and upstream before claiming or publishing. Use the official upstream checker only on a genuine candidate for the full root or its negation.
