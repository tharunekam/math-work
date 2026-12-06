# Obstruction to improving the cubic radix by variable scalar centers

Consider the projective/scalar digit strategy in which high labels run through the macroscopic interval [d,d+1], and over each high coordinate x the scalar representative may be anywhere in a unit interval centered at f(x). The function f need not be affine. Allow an arbitrary common high offset d≥0. Suppose the strategy certifies unequal counts by disjoint normalized scalar intervals modulo the radix β whenever the corresponding high sums can agree. Then its total span coefficient β(1+d) is at least 7 when h=3. Thus a nonlinear choice of scalar representatives, in itself, cannot improve the 7^(−1/3) cubic peak through this uniform interval-separation argument. Exact arithmetic structure of the occupied digits is a different possible input.

More generally, write I=[d,d+1]. At order h the uniform scalar criterion says that whenever x₁+⋯+x_h=y₁+⋯+y_(h−k) with all labels in I, the distance of Σf(x_i)−Σf(y_i) to βZ is at least h−k/2. This is the necessary interval condition because the two scalar widths add to 2h−k. It also follows from the distinct-label interior test if f is continuous, by perturbing the labels inside the single high-sum hyperplane and taking limits. In the interior, tuples with pairwise distinct entries are dense in this hyperplane for the displayed h-versus-(h−k) comparisons, with k≤h−1 and h≥2. We take strict high overlap below so endpoints require no limiting convention.

Fix any K≤h−1 with hd<(h−K)(d+1). Choose H strictly between those endpoints. Each number H/(h−i) for 0≤i≤K is in the interior of I. Define
```
z_i = (h−i) f(H/(h−i))  mod β,       0≤i≤K.
```
The two high configurations consisting of h−i copies of H/(h−i) and h−j copies of H/(h−j) have identical sum H. For i<j, pad both configurations by i common interior labels to reach counts h and h−(j−i). The scalar condition gives
```
distance(z_j−z_i,βZ) ≥ h−(j−i)/2.
```
Sort the K+1 distinct z_i cyclically and add the lower bounds on all successive arcs. If π gives their cyclic index order, the result is
```
β ≥ h(K+1) − (1/2) Σ |π(t+1)−π(t)| ≥ h(K+1)−floor((K+1)²/4).
```
For the second inequality place cuts between each pair of consecutive integer indices in 0,…,K. A cycle crosses the cut with sides of sizes j and K+1−j at most 2 min(j,K+1−j) times. Summing the cut crossings proves the bound, including the two arcs in the K=1 case.

Take K to be the largest overlap index that satisfies the strict inequality, truncated to h−1. Then 1+d≥h/(K+1). If K=0, equal-count h-sum coordinate separation already requires β≥h in the uniform interval method, and 1+d≥h. If K≥1, the span coefficient is at least
```
β(1+d) ≥ h² − h floor((K+1)²/4)/(K+1) ≥ h² − h(K+1)/4.
```
For every odd h this proves optimality of the fixed Farey tag across all common offsets and all variable continuous scalar centers. At K=h−1 the first bound is h²−floor(h²/4); for K≤h−2 the second is at least 3h²/4+h/4, strictly larger than (3h²+1)/4 for h≥3. At h=3 this gives the exact span 7. For even h the unrestricted lower bound is 3h²/4; FareyProjectiveRadix.md gives an explicit tag and offset within four of this value.

There is a sharper zero-offset conclusion in every order. If d=0, choose t_n↓0 along any subsequence such that f(t_n) modulo β converges to a limit z. For any fixed k≤h−1, put k copies of t_n on the larger-count side together with h−k fixed interior anchors. On the smaller side use the same anchors, increasing one of them by k t_n. The equal high sums permit the scalar comparison, and continuity at the anchor makes its change tend to zero. Therefore distance(kz,βZ)≥h−k/2 for all k simultaneously. The Farey lower bound for a single constant phase now applies exactly, including in even order. This argument only needs continuity at one nonzero interior anchor if the scalar criterion already covers repeated labels.

The conclusion concerns the span of an interval proof. Restricting which low tuples can realize the same exact high sum, or using a different finite construction, can evade these hypotheses.