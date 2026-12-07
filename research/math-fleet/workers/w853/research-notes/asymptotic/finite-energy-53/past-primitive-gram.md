# A prefix bound for the Gram term in the order-53 permanent comparison

Let \(m=n-1\), let \(f\) permute \(1,\ldots,m\), and put \(\delta_i=f(i)-i\), \(L=\sum_i\delta_i^2\), \(P_d=\sum_{i\le d}\delta_i\). Each \(P_d\ge0\), \(P_m=0\) and \(\sum_dP_d=L/2\), by the two permutation sum identities. Use the natural symmetric scales and the interval Gram matrix \(G\) of the previous finite-energy proof. With \(U=10^6\), the row error \(b\) satisfies
\[
 U n^4\|b\|^2\le\sum_{d,e<m}G_{de}P_dP_e.
\]
The note in finite-energy-54/primitive-gram-assignment.md derives this by discrete summation by parts and outward interval multiplication.

Put \(t_d=\max(0,\max_{e\ne d,m-d}G_{de})\). Put \(k_d=2(G_{dd}-t_d)\) and add \(\max(0,2G_{d,m-d}-t_d-t_{m-d})\) when \(2d\ne m\). The previous majorant was \(\sum_d(k_dP_d^2+Lt_dP_d)\) for twice the Gram form. The overpayment on an ordinary unordered pair \(e<d\) is exactly \(2P_dP_e c_{de}\), where \(c_{de}=t_d+t_e-2G_{de}\ge0\). Set \(c_{de}=0\) on reflected pairs \(d+e=m\), since their charge already used the inequality \(2P_dP_e\le P_d^2+P_e^2\). Summing any certified lower bounds on these ordinary overpayments preserves a valid upper bound for the row error.

At layer \(d\) the path state specifies the used labels \(B=\{f(1),\ldots,f(d)\}\) and the integer partial energy \(E=\sum_{i\le d}(f(i)-i)^2\). Besides \(P_d\), it determines the total of all preceding primitives:
\[
 A=\sum_{e<d}P_e=\frac{E+2dP_d-\sum_{j\in B}j^2+\sum_{i\le d}i^2}{2}.
\]
Indeed \(E-\sum_{i\le d}(f(i)^2-i^2)=-2\sum_{i\le d}i\delta_i\). Substituting in the displayed expression yields \(\sum_{i\le d}(d-i)\delta_i\).

For each \(e<d\), the sum of the smallest \(e\) elements of \(B\), less \(e(e+1)/2\), is a lower bound on \(P_e\). An upper bound is the maximum of \(P_e\) over all reachable layer-\(e\) states having partial energy at most \(E\). The prefix of the particular permutation is among those states. The exact-energy graph builds the upper table once. Minimize \(\sum_{e<d}c_{de}x_e\) subject to these bounds and \(\sum x_e=A\). Starting from all lower endpoints, assign the unallocated total to coordinates in increasing order of \(c_{de}\), up to each upper endpoint. Moving any available unit to a less expensive coordinate never raises cost. The resulting integer minimum \(C_d\) is at most the cost of the actual primitives.

Use \(S_d=k_dP_d^2+Lt_dP_d-2P_dC_d\) and \(S_m=0\). Then \(2Un^4\|b\|^2\le\sum S_d\). Quantities at a layer depend only on its state, so the assignment dynamic program uses exactly the same states as before. For local curvature \(\kappa\ge3/5\) define \(H_d=\lceil5S_d/(6n^2)\rceil\) and \(H=\sum H_d\); then \(Un^2\|b\|^2/\kappa\le H\). The \(13/20\) variant uses \(\lceil10S_d/(13n^2)\rceil\). The full normal entry verifies its curvature gates whenever a failing local cell is used as a necessary condition.

The auxiliary script past-primitive-check.js forms the full Gram quadratic on every nonidentity permutation at orders 4 through 9 with \(L\le82\). It checks each prefix identity, the greedy charge against the actual ordinary pair savings, and both majorants. There are 24,924 permutations and 193,113 prefix identities, with a strict improvement on 24,818 permutations.
