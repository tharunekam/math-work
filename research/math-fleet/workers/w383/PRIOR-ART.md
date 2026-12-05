# Rule 30 strip prior work and explicit two-column witness

The full registration is [Rule30.centerColumn_frequency_half](https://www.lefttosolve.com/p/Rule30.centerColumn_frequency_half). The orbit below starts from a periodic background. The registered center-column density for a single black seed remains open.

The [Rule30 Open Foundations](https://github.com/lhallee/rule30-open/tree/main/Rule30Open/Foundations) authors established the bulk 2/5 white and 3/5 black bounds with equality and sharpened the strip inequalities. Their [two-column discussion](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/Foundations/PairWhiteDensity.md) states an interval [5/18,1/3] for the sharp universal white fraction. Their four-column discussion reports [11/28,2/5], with its 11/28 endpoint computational. Their width-three value is 1/3 and their width-at-least-five results are stronger than the elementary transport bound recovered in this worker.

## Two-column upper witness

Let bit i of a 15-bit mask denote the cell at column i, counted from zero. Apply Rule 30 to the cyclic neighbors, with left i−1 and right i+1. The five successive row masks 23100, 19271, 31080, 3885, 20965 then repeat from 23100. The columns at −1 and 0 have white counts (1,0,1,1,0) across the five phases. Thus their asymptotic white fraction is 3/10, improving the documented upper endpoint of 1/3 to 3/10. This statement concerns the explicit bound. The original discovery date of this particular traveling pattern has not been established. The lower bound 5/18 remains in force.

The witness arose by enumerating periodic temporal column words. For p-bit words b and c in neighboring columns, the unique word a immediately to their left equals rotR(b,1) XOR (b OR c). A directed cycle of (b,c) ↦ (a,b) gives a spacetime torus. Direct verification of all 75 updates suffices and avoids trusting the enumeration. The durable finite Lean source is `pair15/PairOrbit15.lean`. Its checker will record the exact accepted declaration names and axioms. A separate exact four-column transfer certificate is in preparation.
