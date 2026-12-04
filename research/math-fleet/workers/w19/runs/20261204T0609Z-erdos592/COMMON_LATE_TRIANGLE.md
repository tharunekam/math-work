# A triangle for every winning payoff in the common late-quota family

The kernel-checked theorem `W19CommonLateTriangle.edges` applies to a single increasing height-three pair game. Its root starts on the left. The initial floor is arbitrary, and its Builder subsequence is strictly increasing. The payoff rejects the failed terminal state. Each successful terminal on which the payoff is true has paired Architect histories

    [2,1,3,1,1,0,k+1]      [2,0,1,0,k+5]

for some natural k. A graph on the physical tuples contains the associated edge whenever the payoff accepts that completed pair. The theorem produces x,y,z with all three edges. For a loopless graph this forces three distinct vertices.

The proof fixes one of five terminal labels by thinning to a strictly increasing subsequence. The labels distinguish k = 0, 1, 2, 3 and k ≥ 4. The label is extracted from the actual accepted record. The last class is handled by independent replay, where the successful parameters on the three pairs may be unrelated. In each of the other four classes both complete records are fixed by the strengthened payoff. Every new Architect witness in the replay still comes from an actual winning successor. The four explicit scripts first reach a legal simultaneous C finish at their 33rd, 34th, 36th and 39th marks, respectively. The physical cursor transfer completes AB even when A and B retain different unread headers in their other projections.

The conclusion of `W19CommonLateTriangle.common` keeps the six payoff records as well as the three physical tuples. Both results apply to the stated infinite language, including whenever Builder determines an unbounded parameter only after the play starts. Proving the ordinal partition result requires arguments for other shape languages and for graph payoffs without this support condition.

COMMON_LATE_TRIANGLE_VERIFIED.json binds nine additional sources and their axiom receipts to the ten-module independent replay checkpoint. All 21 new public checks use only standard axioms. The finite programs are ordinary Lean proof terms and can be checked without running their Python source generator.
