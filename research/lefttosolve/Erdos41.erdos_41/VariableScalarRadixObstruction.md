# Obstruction to improving the cubic radix by variable scalar centers

Consider the projective/scalar digit strategy in which high labels run through the macroscopic interval [d,d+1], and over each high coordinate x the scalar representative may be anywhere in a unit interval centered at f(x). The function f need not be affine. Allow an arbitrary common high offset d≥0. Suppose the strategy certifies unequal counts by disjoint normalized scalar intervals modulo the radix β whenever the corresponding high sums can agree. Then its total span coefficient β(1+d) is at least 7 when h=3. Thus a nonlinear choice of scalar representatives, in itself, cannot improve the 7^(−1/3) cubic peak through this uniform interval-separation argument. Exact arithmetic structure of the occupied digits is a different possible input.

More generally, write I=[d,d+1]. At order h the uniform scalar criterion says that whenever x₁+⋯+x_h=y₁+⋯+y_(h−k) with all labels in I, the distance of Σf(x_i)−Σf(y_i) to βZ is at least h−k/2. This is the necessary interval condition because the two scalar widths add to 2h−k. It also follows from the distinct-label interior test if f is continuous, by perturbing the labels inside the single high-sum hyperplane and taking limits. In the interior, tuples with pairwise distinct entries are dense in this hyperplane for the displayed h-versus-(h−k) comparisons, with k≤h−1 and h≥2. We take strict high overlap below so endpoints require no limiting convention.

Fix K≤h−1 such that (K+1)d<d+1. Choose x>d with (K+1)x<d+1, and put
```
z_i = f((i+1)x) − (i+1) f(x)   mod β,       0≤i≤K.
```
For i<j, add j−i copies of x to (i+1)x to get (j+1)x, padding both sides with h−(j−i)−1 common high labels in the interior of I. The scalar condition gives
```
distance(z_j−z_i,βZ) ≥ h−(j−i)/2.
```
Sort the K+1 distinct z_i cyclically and add the lower bounds on all successive arcs. If π gives their cyclic index order, the result is
```
β ≥ h(K+1) − (1/2) Σ |π(t+1)−π(t)| ≥ h(K+1)−floor((K+1)²/4).
```
For the second inequality place cuts between each pair of consecutive integer indices in 0,…,K. A cycle crosses the cut with sides of sizes j and K+1−j at most 2 min(j,K+1−j) times. Summing the cut crossings proves the bound, including the two arcs in the K=1 case.

For a general common offset d, overlap of h and h−k extends to d<(h−k)/k, whereas the particular chain of multiples only extends to d<1/k. The chain therefore proves an unrestricted optimality statement for d=0 at every odd h: take K=h−1, obtaining β≥h²−floor(h²/4), exactly the Farey tag coefficient. For larger d this note makes the following full conclusion in the cubic case.

If h=3 and d<1/2, K=2 in the chain gives β≥9−2=7. If 1/2≤d<2, a high equality with three labels on one side and two on the other exists in the interior, because 3d<2(d+1). Its scalar interval alone gives β≥5, hence β(1+d)≥15/2. If d≥2, even the single-count three-fresh coordinate split uses β≥3 in the uniform interval method (take two high triples tending to the same interior configuration, with independent scalar labels); hence β(1+d)≥9. The first case is attained at d=0 by SevenRadixSingerExtension.md.

The conclusion concerns the span of an interval proof. Restricting which low tuples can realize the same exact high sum, or using a different finite construction, can evade these hypotheses.