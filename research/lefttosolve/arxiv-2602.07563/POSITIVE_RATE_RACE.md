# The positive-rate physical matching identity

Take an m-row, (c+1)-column board with independent rate-one exponential ordinary costs. In each column add a separate rate-h ghost clock. Physical matchings use each column at most once and each ordinary row at most once. Any number of ghost edges may be used. Fix a distinguished column b. Let P minimize cost among j-edge matchings that avoid b, and let S minimize cost among all (j+1)-edge matchings, where j+1 ≤ m and j ≤ c. Write g(T) for the number of ghost edges of a matching T, and C(T) for its cost. Distinct physical supports have different costs almost surely. All edge costs are nonnegative almost surely.

For d ≥ 0 let M_d be the expectation of exp(z C(S)) on the event g(P)=d, and let L_d be the expectation of the same random variable on the event g(S)=d. If the expectations are absolutely integrable, set r=m−j+d. Then

$$
L_{d+1}=\frac{h}{r+h} M_d+\frac{r+1}{r+1+h}M_{d+1},\qquad
L_0=\frac{m-j}{m-j+h}M_0.
$$

## Which information decides an old optimum?

Fix an admissible proposed old support p. Its ordinary rows form U and its ghost columns form G. Expose all entries in G, the ordinary costs on U in every remaining column, and, for each column outside G, the minimum of its ghost clock and every ordinary clock from a row outside U. Do not expose the identity of the minimizing clock in these remaining columns. In each column of G the outside ordinary minimum is also available, since all ordinary entries there are exposed. There is at least one outside ordinary row, because j<m.

Regard each ghost column as its own augmented row. Such a row can only serve the column with the same label. The old augmented rows are the ordinary rows U and the ghost rows G. The proposed old cost p₀=C(p) and each minimum f(e) among permitted outside rows of column e are now exposed. Choose the finite, measurable cutoff

$$
 B=|p_0|+\sum_e |f(e)|+1.
$$

Give each forbidden clone edge cost B+1 in an auxiliary complete assignment. Since ordinary costs are nonnegative, a matching costing at most B uses no forbidden clone. The old optimum and the full optimum both cost at most B. For the full optimum this follows by adjoining to p a cheapest outside edge at b. This cutoff avoids dependence on the unobserved ordinary prices.

In the smaller board, optimality of p is determined by tests against competitors with at most one outside augmented row. This is the one-component matching exchange lemma: a cheaper competitor decomposes, relative to the proposal, into disjoint alternating paths or cycles, and some single component lowers cost. Terms for unchanged or occupied rows are exposed. The outside row, if needed in the selected component, can be replaced by a cheapest outside row of its column without colliding with a retained row. Thus the physical event P=p is measurable with respect to the exposure, up to the null set of ties. At j=0 the old support is empty and the event is the entire space.

## Which column decides the extra ghost?

Insert a private dummy row for the small objective and match it to b; compare the resulting augmented matchings of size j+1. The component-switching argument for a unique smaller physical optimum implies that every old augmented row remains present in S, including each old ghost row. A change on any other alternating component would be an admissible change of both optima and, if nontrivial, contradict smaller uniqueness or larger optimality. There is exactly one new augmented row.

Minimize over all templates with one new row, using its column minimum instead of its hidden row identity. The physical optimum occurs among the templates. Conversely, the minimizing template can be filled by a cheapest outside row. Its price is no larger than the physical optimum and consequently is at most B, so the chosen filling has physical support and equals S by uniqueness. Both the resulting full price and the new column J are measurable functions of the exposure on P=p; choose a deterministic finite ordering for ties. The new column lies outside G. Otherwise, the retained ghost edge at that column already fills it. A default value b makes J an eligible measurable selector even off the event P=p. The change g(S)−g(p) is one precisely when the ghost wins the race in column J.

## The rate and the sum over physical supports

Conditional on the exposed information, each eligible column's hidden winner label is independent of its minimum and of all the other exposed data. This follows directly by multiplying the joint densities of independent exponential clocks. Its probability of being the ghost is h divided by h plus the number of outside ordinary rows. The same identity holds for J: partition into the finitely many measurable events J=e and apply the fixed-column identity to each. On P=p the full cost is exposure-measurable, so exp(z C(S)) can multiply this equality. Integrability suffices for complex z; no real-parameter continuation is needed here.

When g(p)=d, exactly j−d ordinary rows are occupied. Hence the fraction is h/(m−j+d+h), constant throughout that level. Summing over the finitely many p with g(p)=d, then adding the ordinary winners from the level d+1, gives the displayed formula. The d=0 endpoint follows because the ghost count never decreases. The cyclic ordinary competitor bounds ensure integrability for the physical tilts used in the proposed recurrence.

The CLT calculations and numerator computations use other parts of the recurrence. This note addresses the positive-rate probabilistic identity. The full all-rank disk conjecture remains open. The component-switching lemma for physical optima has passed Lean; the complete measured race and final recurrence assembly have separate verification in progress.
