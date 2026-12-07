# Marked-rank pair demands at arbitrary weights

Let T be a side of a fixed generic stationary support with n vertices of positive limiting weights p_i, in nonincreasing order. Choose any upper bound m on the rank of its predecessor columns on the opposite marked rows. Let E be the set of same-side pairs joined by at least one selected path face. Put

    f_m(k)=b_m(k)+(k−2m)_+,  f_m(0)=0,
    a_m(k)=floor((k−1)/m)+1_{k>2m}.

Here b_m counts the edges of m balanced cliques. The hereditary graph bound in PAIR_INERTIA_EDGE_BOUND.md implies the weighted demand

    Σ_{ij∈E} p_i p_j ≥ Σ_{k=1}^n a_m(k)p_k².

Indeed f_m(k)−f_m(k−1)=a_m(k), with all increments nonnegative. Each kth prefix has at least f_m(k) edges. Weight these counts by p_k²−p_{k+1}², with p_{n+1}=0. Every pair is counted with its smaller endpoint weight squared. Each actual product is at least that amount.

A second bound retains the full product for inhomogeneous independent subsampling. For any threshold h>0 let θ_i=min(1,p_i/h) and N be the sum of independent Bernoulli variables with parameters θ_i. Then

    Σ_{ij∈E} p_i p_j ≥ h² E[f_m(N)].

Every realized subset of size N has at least f_m(N) edges. Its expected edge count is Σ_{ij∈E}θ_iθ_j. Multiplication by h² gives the claim. The expectation is a one-dimensional Poisson-binomial convolution and may be maximized over h. The threshold and sorted inequalities are independent bounds on the same weight.

For b on the opposite side let M_b be its total missing marginal, and c_i the number of opposite vertices that i points to. Each pair ij in E contributes p_i p_j to M_b for at least one selected middle. Since the stationary equations are 8 M_b = 6 Σ_{i→b} p_i r_i−3r_b², 

    8 max(Σ_k a_m(k)p_k², h² E[f_m(N)])
      ≤ 6 Σ_i c_i p_i r_i − 3 Σ_b r_b²

for every h>0. M_b may include selected triples with b as an endpoint as well; dropping these extra nonnegative terms preserves the upper bound. No lower bound on the weight of a selected middle enters this estimate. Apply the same argument on a subset of one part with the rank of that subset, keeping the full opposite marginal budget on the right.

Run `node verify_weighted_inertia_demand.mjs` to check both weighted inequalities by exact integer arithmetic on every 5-vertex graph under three endpoint weight patterns and three Bernoulli thresholds.