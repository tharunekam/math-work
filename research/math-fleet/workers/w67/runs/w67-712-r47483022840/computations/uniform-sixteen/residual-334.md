# Structure of a hypothetical sixteen-colour violation

Only E=334 and A≥91 remained after the complete 335-edge test and the 333-edge pseudoforest argument. Remove surplus directions to take A=91. There are 29 blank pairs. Every fifteen-colour deletion has A′=91−15+b≥76. For 275 ordinary edges all fourteen-colour deletions have size 220, so the fourteen-colour direction bound gives 13A′≤15·65 and A′≤75. For 274 ordinary edges there must be at least three size-220 deletions: their total ordinary size is 12·274=3288 whereas two maxima and thirteen size-219 sets total only 3287. Thus the archived 280-class enumeration over pairs of maximum deletions in near-order15-16-maps covers this case. All 280 representatives have fewer than 76 arcs, in 12020 exact search nodes. This excludes every fifteen-deletion with 274 or more ordinary edges, hence all ordinary degrees in a hypothetical violation are at least 61.

Write dᵥ=6+uᵥ, h for the number of missing ordinary triples beyond outgoing forks, bᵥ for blank degree and hᵥ for incident exceptions. Counting gives Σu=−5, Σu²=27−2h, 0≤h≤11, and ordinary degree at v is
`45+5bᵥ−uᵥ(uᵥ+1)/2−Σ(i→v)uᵢ−hᵥ`.
Every subset avoiding these h triples has at most its order in blank edges, by the fork-covered characterization.

Consequently h≥3. For h=0, 29 blank edges exceed 16. A vertex meeting every exceptional triple would have to remove at least 29−15=14 incident blanks, giving outdegree at most one and u≤−5. At h=1 this is impossible for all three vertices of the unique triple by Σu²=25; at h=2 it is impossible for even one vertex by Σu²=23. If h=2 its two exceptional triples must therefore be disjoint. Deleting one vertex from each must remove at least 29−14=15 blank edges, so the six vertices of the exceptions together account for at least 45 blank incidences.

For h=2 put L=Σ max(−u,0). The bound u²≥3|u|−2 at all integral u gives Σ|u|≤18, and its parity is odd. Thus L=(Σ|u|+5)/2≤11. From the ordinary degree floor 61 we have 5bᵥ≥16−L, so all bᵥ≥1. If bᵥ=1 we need L=11, uᵥ=0, and every negative deviation at an incoming source: equality forces uᵥ(uᵥ+1)=0 and v itself cannot be negative. In that case Σ|u|=17. Applying u²≥3|u|−2 to the nonzero vertices only shows there are at least (51−23)/2=14 nonzero deviations. At most two vertices can have b=1. Consequently the ten vertices outside the exceptional triples contribute at least eighteen additional blank incidences, incompatible with the total 58.

The remaining E=334,A=91 cases therefore have h=3,…,11 and minimum ordinary degree at least 61.

## Improved score restriction from fourteen-colour equality

A fifteen-colour deletion with at most 274 ordinary edges has score at most 624. Indeed 13B′−2E′≤7575 by summing the fourteen-colour cap 505, and 13·625−2·274=7577. Every deletion of the residual sixteen-colour family has at most 273 ordinary edges, including when surplus directions are restored: deleting directions preserves the ordinary skeleton. Each ordinary edge on sixteen colours survives thirteen deletions and each direction survives fourteen, hence 14B−2·334≤16·624. This gives **B≤760**. A counterexample to 5/9 must therefore have E=334 and A=91 or 92. The global maximum lies between the witness score 755 and 760 inclusive.

At A=91, put Dᵥ=61+tᵥ for the ordinary degree. The deletion score is 2(273−tᵥ)+76+bᵥ=622−2tᵥ+bᵥ. Thus bᵥ≤2+2tᵥ at every point. At A=92 the corresponding inequality strengthens to bᵥ≤1+2tᵥ. In both cases Σtᵥ=26.

The subsequent score760/RESULT.md excludes A=92. The unit interval above 5/9 now consists of the single score B=759 at A=91.
