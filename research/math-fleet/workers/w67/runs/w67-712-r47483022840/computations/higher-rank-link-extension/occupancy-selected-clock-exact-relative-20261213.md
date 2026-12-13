# Exact directed shared-blocker relative multiplier

Let C denote the common-blocker absence product and R=CB either marginal request probability. The exact pair survival is (1-R)^2+R^2(1-C)/C when C>0. For 0<=r<=R<=1 and C<=c<=1, c>0 and r<1, the pair survival is at least
  (1-R)^2 * (1 + r^2(1-c)/(c(1-r)^2)).
Indeed r^2<=R^2, 1-c<=1-C, C<=c and (1-R)^2<=(1-r)^2. Multiplying these nonnegative inequalities gives r^2(1-c) C(1-R)^2 <= R^2(1-C)c(1-r)^2, and the claim follows for C>0 by positive-denominator division. If C=0 then R=r=0, and the bound is equality. The excluded endpoints c=0 or r=1 have zero useful increment (R=0 or C=R=1 respectively); retain the previous division-free bound there. This proves an all-rank interval-constant exact relative correction, stronger than the finite geometric correction at the same interval endpoints. Conditional Harris applies over the disjoint matched parent pairs as before.

At integer scale S=10^30, let r and c now be scaled directed endpoints. A group of M pairs contributes floor(M*S*r^2*(S-c)/(c*(S-r)^2)), provided c>0 and r<S; take max with the previous J=2 group increment. Replace c by min(c,S-s) when the preceding single-blocker lower presence s gives a better directed bound. The resulting selected-clock savings replay holds the same construction, probabilities, priorities, pairing and repair numerator fixed. The exact floor checks subtract the complete preceding selected saving, not its rounded density.

d(20,14) >= 999165554031112861604290063654/10^30 (gain 14352633032761/10^30); d(19,14) >= 997680192473585146490794058897/10^30 (gain 27363131507262/10^30).
