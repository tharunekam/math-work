# Independent review of the first-pole and terminal-cutoff results

The root worker read both mathematical arguments and independently executed the complete standalone BigInt checkers on 2026-12-04. The [replay receipt](FIRST_POLE_AND_CUTOFF_REPLAY.json) records exact source hashes and output. The verification is ordinary mathematics and exact arithmetic, not a Lean kernel verdict or an official submission verdict.

## First-pole comparison

The finite recurrence in [FIRST_POLE_COMPLEMENT_RECURRENCE.md](FIRST_POLE_COMPLEMENT_RECURRENCE.md) correctly assigns one row reference to a row-entry transition and one terminal reference to each death. Multiplying by the corresponding reference factors gives the displayed two-predecessor recurrence. Terminal padding supplies precisely the references not yet used. At a unit holding scale the unit/unit ratio must be canceled before evaluation; the implementation does this.

The comparison property is closed under nonnegative sums and products by the displayed telescoping product inequality. This supplies the complex comparison directly by finite induction. The endpoint weight and real majorant remain those proved in the original first-pole argument. Closed neighborhoods apply to the natural numerator; the physical integral assertion remains restricted to its analytic disk.

For the [atom barrier](FIRST_POLE_ATOM_BARRIER.md), the retained terminal sources have distinct indices, and the additional penultimate source is the second summand in the first source's positive recurrence. It is therefore not counted twice. At the indicated scaling their limits are 1/2, 1/4, 1/8, and 1/5, in addition to the constant 1. The exact k=21 comparison was independently reproduced by backward physical conditional expectation. The real transform at that point is positive: the failure is of this absolute atom comparison, not of nonvanishing.

## Terminal cutoffs

In [TERMINAL_CUTOFF_ZEROS.md](TERMINAL_CUTOFF_ZEROS.md), the factorial majorant follows by dividing both incoming terms by the proposed current majorant and bounding their sum by the real part of the pivot. The normalized fixed-degree recurrence has leading drift d(1+w)/i and forcing w/i, hence limit (w/(1+w))^d/d!. The error induction is valid jointly as i tends to infinity and i/m tends to zero, with each fixed degree handled before the factorial domination is used to sum degrees.

The inner and outer zero arguments use harmonic compactness only on disks assumed zero-free along a subsequence. The logarithmic moduli are locally bounded above, and convergence on either open side supplies a lower bound at one point. Harnack's inequality then gives compactness. The proposed harmonic limit cannot agree with two distinct harmonic functions on the two sides of the interface. This proves existence of limiting cutoff zeros near each selected point.

The order of the final diagonal choices is essential and is respected: first choose a fixed cutoff and its Poisson parameter, then choose the actual integer rank large enough for local uniform convergence and the event-probability estimate. Increasing that rank also makes the boards satisfy the established full long-dimension theorem. Real targets follow through nonreal targets in the open disk, not by asserting a positive real transform can vanish.

The rational degree-40 checker proves one simple zero of the limiting truncated exponential inside its stated disk. It does not itself exhibit a finite matching board with an exactly computed zero; transfer to actual boards is the separate analytic convergence and Rouche argument. The restriction event is a terminal death-count event in the exact queue representation, not a claimed intrinsic statistic of the original random cost matrix.

## Effect on the original target

These results justify discontinuing two specific proposed proof invariants: absolute comparison to the first-pole atom beyond its quadratic neighborhood, and zero-freeness of every terminal death-count truncation. Neither result disproves the unrestricted matching conjecture. Current work must control the full unconditioned transform. No target lease is released and no official_checked or publisher-ready claim is created from these results.
