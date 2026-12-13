# Curvature-corrected joint selected-clock lower survival

This strengthens the existing repeated-fibre construction's conditional survival estimate, without changing its probability arrays, priorities, repair orbits or fibre count. It is disjoint from foreground upper bounds.

On a positive-length common selected-clock subcell [t0,t1], write u=(t-t0)/(t1-t0). For each incidence class i, use the established pointwise lower factor
f_i(u)=1-A_i(x_i-d_i*u)^e_i, where 0<=A_i<=1, 0<=d_i<=x_i<=1, e_i is a nonnegative integer, and its multiplicity L_i is a nonnegative integer. Here A_i can be the directed upper prefix probability: the function with that exact A_i is itself a pointwise lower bound. Let h_i(u)=(1-u)a_i+u b_i with 0<=a_i<=b_i and directed endpoint lower values. Define

C_i = A_i * choose(e_i,2) * d_i^2 * (x_i-d_i)^(e_i-2) if e_i>=2, and zero otherwise.

Then f_i(u) >= h_i(u)+C_i*u*(1-u). Indeed f_i''(u)=-A_i*e_i*(e_i-1)*d_i^2*(x_i-d_i*u)^(e_i-2) <= -2*C_i. Thus f_i(u)-C_i*u*(1-u) is concave and equals f_i at both endpoints. It dominates its endpoint chord, which dominates h_i. This argument also holds with any nonnegative downward approximation to C_i. For e_i=0 or 1 the ordinary chord suffices.

Put H(u)=product_i h_i(u)^L_i and
B(u)=sum_(i:L_i>0) L_i*C_i*h_i(u)^(L_i-1)*product_(j!=i) h_j(u)^L_j.
Expanding the product of the nonnegative corrected factors and retaining only zero- and first-order curvature terms yields
product_i f_i(u)^L_i >= H(u)+u*(1-u)*B(u).
No division by h_i is required, so zero endpoints and arbitrary finite multiplicities are permitted.

B has nonnegative coefficients as a polynomial in u, since h_i has nonnegative constant and slope. In particular it is convex on [0,1]. The probability density 6u(1-u) is symmetric with mean 1/2. Jensen gives integral_0^1 u(1-u)B(u) du >= B(1/2)/6. Combining with the already proved five-node rule Q5 for H proves the all-rank curvature-corrected inequality

integral_0^1 product_i f_i(u)^L_i du >= Q5(H)+B(1/2)/6.

It is strictly stronger than Q5(H) whenever some L_i*C_i>0 and the corresponding product of midpoint powers is positive. It remains valid after conditional positive association and length-weighted averaging of consecutive subcells, as in the previous selected-clock construction. The same proof permits any previous valid quadrature for H. No new claim about the unrestricted extremal density is made.

## Directed implementation and exact replay

Use the identical five-node estimator and quarter cells, adding a first-order product accumulator at each midpoint. For scaled midpoint h, scaled C and L, form base=power(h,L,down), cor=floor(L*C*power(h,L-1,down)/S). With old midpoint accumulators B0,B1 update B1=floor((B1*base+B0*cor)/S), B0=floor(B0*base/S). Use zero correction when e<2 or L=0. For e>=2 use the fixed upper prefix as A and round d and right endpoint (1-p*t1) down before the nonnegative powers/products in C. Average Q5 and first-order term together with denominator 6*1750 and actual subcell lengths. Discard any partial correction after the old replay's early exit. Keep the maximum of this lower estimate and all prior valid ones.

The replay reconstructs the selected-clock part of the previous executable with the exact pinned input arrays and parent order changes. It reproduces the previous five-node win/evaluation counts in both rank-14 cases, and checks the pinned denominator and old exact floor. It changes only the selected-saving contribution to the pinned previous exact repair-minus-saving numerator, by the computed difference between the old and new selected-clock lower survival sums. The full repair enumeration is not rerun here; it is inherited unchanged from the pinned five-node receipt.

At (r,g,q)=(14,6,277), the exact numerator over 10^30 improves from 999165554031060455859716485797 to 999165554031109250572977028674, gain 48794713260542877. There are 641 corrected-estimator wins, 344632 curvature class evaluations and 16 changed child-type contributions. At (14,5,246), the exact numerator improves from 997680192473535377797500196422 to 997680192473580565420900170471, gain 45187623399974049, with 727 corrected wins, 245760 evaluations and 18 changed child-type contributions. Both use exact BigInt arithmetic and directed floors.

The separate exact polynomial regression evaluates the true integral using integer coefficients and common denominators, compares the five-node and corrected estimates, and checks the pointwise curvature inequality on nine rational points for each expanded factor. It passes 3150 single/multi-class instances (1173 with positive correction; 1437 strict gaps below the true integral), and 99225 pointwise comparisons. These tests supplement rather than replace the all-order proof.

Replay invocation: parse the last JSON fenced block of each of the two Markdown inputs, the parent-specific pruning JSON and five-node receipt JSON identified by the replay receipt; call curvatureReplay(prior,prev,local,baseline). Run the standalone regression with Node. Neither the complete analytic construction nor the registered root has a new Lean proof here.
