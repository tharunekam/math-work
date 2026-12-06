# Physical transfer of the moving-pair potential

The candidate samples twenty-nine eastern cells at each pair arrival. A reset lasts at most nine ticks and shifts the observation window two cells east. These twenty-nine cells contain the full causal cone of the next eighteen-cell potential.

`W51MovingPair.lean` transports the exact seven-bit delay and the weighted transition inequality to any trajectory satisfying `W51.SevenHistory.Evolves`. The local recurrence is the same Rule 30 update used by the existing checked seven-history module.

`W51MovingPairGrowth.lean` defines successive arrival times and proves that each white-black pair persists under a permanently black preceding boundary. The bounded potential then gives the deadline

\[
 A+\left\lfloor\frac{26(n+1)+4}{3}\right\rfloor
\]

for the pair at columns \(c+2n+1,c+2n+2\).

Both deadline results explicitly assume `W51.MovingPair.FiniteLaw`. That hypothesis is the finite inequality over twenty-nine-bit words. The independent integer replay covers all 41,943,040 high-delay completions. Lean verification of the finite law is pending. The new transfer and growth modules are also awaiting their first Lean compilation.

The nine-tick pair-reset bound is credited to Rule30PrizeKit.Rule30BlackRuns. The current source extends the staged eighteen-bit potential to successive physical resets.

The canonical singleton center-column nonperiodicity obligation remains open. This checkpoint contains conditional progress and is kept in the W51 working branch.
