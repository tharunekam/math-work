# The constant black driver in reduction R2

The index conventions and the formulation of H1/H2 follow Hee-San's [western-half reduction](https://github.com/lefttosolve2/open-math-agents/blob/77f8f00fd8423a479880820cf7adb0bdc824b532/reductions/Rule30.centerColumn_not_eventually_periodic.R2.lean). The boundary site is index zero, immediately west of the prescribed driver.

For a black driver the alternating initial ray, white at even western indices, is stationary. The earliest index of disagreement with this ray is exactly the first time the forced boundary turns black. If the initial support lies strictly below K, the largest attainable first black time is the least odd index greater than or equal to K. Truncations of the stationary ray attain it for every K.

The comparison works for any prescribed common driver. Two initial rows with first differing index d give the same boundary observations at ages below d, then differ at age d. The local update permutes the western input for each fixed pair of eastern cells. A discrepancy advances by one site at each tick.

The Lean source contains six exported checks. The stock build is pending. The finite census tests all 61,440 pairs of nonwhite words of periods 1 through 6 with initial support below 9. The latest first R2 witness is at tick 58. The accompanying script replays extremizers independently in coordinate form. General H1, H2, and the singleton-center theorem remain open.
