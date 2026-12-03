# Exact numerator at the first pole

Normalize the numerator P(0)=1 and write αᵢⱼ=mn(i−j)/[k(m−j)(n−k+i)], where j counts prior deaths. Assume the holding-path representation supplied by Wästlund’s transform recursion. Then for all positive k≤m,n,

$$P(1)=\frac{k!}{k^k}\prod_{1\le j<i<k}(1-\alpha_{ij}).$$

Indeed αₖ₀=1. In the complement-product formula for P(1), any path missing (k,0) contributes zero. The remaining paths have all k births before any death. Their initial event has probability ∏_{i=1}^{k−1}(m−i)/m=(m)ₖ/mᵏ, with falling factorials. Every surviving path omits the same interior states 1≤j<i<k, and it visits all first-column states.

For m>k, the probability of r deaths in the final stage is (k)ᵣ(m−k)/[(m)ᵣ(m−r)] for 0≤r<k and (k)ₖ/(m)ₖ for r=k. The missing final-state marks have indices r<j<k. For them, 1−αₖⱼ=j(m−k)/[k(m−j)]. Multiplying the probability and these marks gives

$$\frac{k!}{(m)_k}\binom kr\big((m-k)/k\big)^{k-r}.$$

For r=k this reduces separately to k!/(m)ₖ. Summing by the binomial theorem and multiplying by the initial-event probability gives the claimed prefactor k!/kᵏ. For m=k the last horizon is infinite, forcing r=k and the same answer. The proof also covers n=k and k=1. All interior factors are strictly positive because i<k, j>0 and the numerator of 1−αᵢⱼ is (k−i)[m(n−k)+kj]+j(m−k)n. This establishes boundary positivity; it does not control complex zeros elsewhere.

## Independent recurrence checks

I evaluated the numerator directly from the published equation (41), using the exact rational interpolation in `queue/wastlund41.py`. The equality held in 63 examples (k=1,…,7, with m−k and n−k independently 0,1,2). In these same examples, polynomial division of P′/P and addition of the explicit pole power sums reproduced all 756 scalar-cumulant values from `integer_ghost.hpp` at orders 1,…,12 after scaling. The path argument is the proof for all k.
