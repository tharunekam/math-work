# Uniform spatial recurrence for Rule 30

Start with any nonempty finite black set on the integer line and evolve Rule 30. At time h let M count all black cells. Let F count those black cells whose own position was white at every earlier tick 0,…,h−1. For each integer s ≥ 90, put P = 2^s and H = 2s(P+1)+2. The checked result is

```
h ≥ 4P(H+2)    ⇒    sF ≤ 60M.
```

The threshold is at most 16(s+1)4^s. Consequently the fraction F/M is O(1/log h), uniformly over the size, shape and diameter of the initial black set. In the genuine singleton orbit, at age t look back h(t) ticks, with h(t) ≤ t. For every choice h(t) → ∞, the fraction of black cells in row t that were white throughout their preceding window tends to zero. The integer quantifiers of this limit are verified in **UniformHorizon.lean**. **UniformRowReturns.lean** proves the estimates for each individual finite row. The registered temporal frequency of the single center cell remains open.

**LocalRecurrence.lean** treats any infinite initial configuration. Across an interval of n sites it gives sF ≤ 60(M+4h+2), where both F and M count only those n sites. **PeriodicRecurrence.lean** removes the boundary term exactly when the starting row is spatially periodic. No temporal periodicity assumption enters that theorem.

## Proof

For any initial row whose first black site is at position zero, at least s of the first H cells behind the left-moving front are black at age h. The eastern initial half is arbitrary. **LeadingPairs.lean** and **LeadingCensus.lean** prove this via finite prefix clocks and left-invertibility. **FrontExcision.lean** transfers the census to the right-hand endpoint of every sufficiently long initially white gap. Only the first few frontier cells can see an older site on the far side of that gap.

The first arrivals in an initial white gap can lie at distance h from an endpoint or at the unique midpoint. **FirstArrival.lean** proves this directly from the two extreme light-cone propagation patterns, and **ArrivalTally.lean** bounds their number by three. In each short gap a persistent white cell latches its eastern neighbor black, forcing a row of black cells of one parity class. Each black cell can pay for at most two such arrivals. **NearSum.lean** checks the double count, **GapInduction.lean** sums the disjoint long-gap contributions, and **ExteriorReturns.lean** controls the two sites beyond the initial black endpoints.

## Verification

Run `python3 check.py` with the pinned Lean 4.33.1 binary on PATH. The checker includes all 41 project modules, compares their exact SHA-256 source digests, compiles in an empty object directory with warnings treated as errors, and verifies every axiom report. The 16 sources in this directory contribute 32 axiom audits.

## Finite waiting times at a fixed cell

Let the center be white. If the nearest black on its right is at distance d, **FiniteWhiteFiber.lean** computes its next black observation directly from the current row. Read the row westward, including the center at depth zero. The predicted bit is white up to depth d−1, black at depth d, and thereafter black exactly at the odd depths. The first disagreement at depth h is equivalent to a first black observation at time h. The proof uses the finite necessity in WhiteProfile, which credits David Condrey’s zero-trace fiber, and proves the finite converse by propagating the template.

**MeetingFronts.lean** treats a white center with its two nearest black sites equally far away. At distance d+1 the first colliding fronts leave a white center with a black eastern neighbor. One tick later its bit equals the old bit one site beyond the western front, toggled d times.

## Recurrence in clipped intervals

For the same horizon threshold, **LocalEight.lean** gives sF ≤ 60M + 8s across an interval of any width in any orbit. Near both ends up to eight unpaid first arrivals suffice, independently of the horizon. **RightFrontIsolation.lean** proves that an arbitrary prescribed finite terminal profile at the right-moving front has a finite initial preimage. In particular a terminal fresh black can be isolated across an arbitrarily long window, so a local endpoint allowance is necessary.
