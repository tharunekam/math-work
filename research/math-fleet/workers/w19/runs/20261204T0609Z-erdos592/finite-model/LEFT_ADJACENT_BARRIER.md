# Necessary gap heights on both sides of every maximum

For every decomposition X=P++[h]++S with h a global maximum, any
triangle-avoiding inside win with the fixed records of X and Y forces
Y=Q++[j,k]++R, where |P|=|Q|+1, |S|=|R|+1, j<h and k<h.
Thus both neighbors exist even for a maximum chosen among many ties.

W19LeftHostTriangle.realize constructs three physical trees for the
left-adjacent case j≥h and W19LeftHostTriangle.triangle executes the
associated fixed-record play. B completes BC before A completes AC.
W19LaneSwap exchanges the two lane marks throughout C's entire physical
tree while preserving both projected profiles. W19PrefixMaskTurns
justifies prepending arbitrary AB-only prefixes to existing itineraries.

W19MaximumBarrier.barrier combines the preceding-neighbor and
following-neighbor constructions with the two endpoint schedules.
W19MaximumBarrier.dominatingRight gives an exact triangle whenever
every Y height is at least every X height.
W19MaximumBarrier.flatThree covers arbitrary ternary X and a right
profile consisting entirely of height three, with no bound on the length.
All game conclusions retain the original fixed records and root win.
