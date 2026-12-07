# Rule 30 recurrence across a spatial row

Start with arbitrary black and white cells on the integer line. Assume all cells strictly west of position zero are white and the cell at zero is black. The initial eastern half-line may be arbitrary. For every natural number s, let P = 2^s and H = 2s(P+1)+2. At every age h ≥ 4P(H+2), at least s of the H cells starting from the left-moving front −h are black. The statement, including its quantifiers and numerical constants, is proved in **LeadingCensus.lean**.

**FrontExcision.lean** transfers the count to a black site preceded by a finite white gap. If only the first e frontier positions can see an earlier black site, the remaining census loses at most e black observations. **FirstArrival.lean** identifies the possible first black observations at time h inside an initially white gap. Each such site is h steps from an endpoint or is the midpoint, giving a bound of three per gap in **ArrivalTally.lean**.

**NearSum.lean** double counts explicit black observations forced by first arrivals. For each arrival which forces m+1 sites of specified parity, a black site receives at most two charges whenever 12m ≤ h. **FarGap.lean** bounds s times the number of arrivals in one sufficiently wide gap by twelve times the black population of the corresponding settled front.

These results apply to the spatial population of complete terminal rows. The LeftToSolve single-seed center-frequency conjecture remains open. The worker continues the finite summation across gaps needed for the uniform recurrence estimate.

Run `python3 check.py` with the pinned Lean 4.33.1 binary on PATH. The script checks the exact sources, compiles the whole transitive project dependency closure in an empty object directory, and verifies each declaration's axiom output.
