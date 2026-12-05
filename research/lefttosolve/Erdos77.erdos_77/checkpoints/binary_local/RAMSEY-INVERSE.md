# Inverse extremal graph formulation of Erdős 77

Let H(N) be the minimum, over simple graphs G on N vertices, of max(cliqueNum(G),cliqueNum(complement G)). Equivalently k≤H(N) if and only if R(k)≤N. RamseyOrderInverse.lean constructs H from the first cutoff, proves this adjunction, and exhibits an actual extremizing graph for every N.

The proposed transfer is that R(k)^(1/k) tends to a specified L>1 exactly when H(N)/log N tends to 1/log L. Forward, R(H(N))≤N<R(H(N)+1) sandwiches log N/H(N). Reverse, H(R(k)−1)<k≤H(R(k)) sandwiches log R(k)/k; replacing log(R(k)−1) by log R(k) costs at most log 2 once R(k)≥2. The integer inverse handles any plateau of the threshold function. This reformulates the original unknown value as the growth constant for the smallest maximal homogeneous clique in an arbitrarily colored N-vertex complete graph. It does not determine that constant or prove convergence.

The finite and analytic source checks are being prepared against the already verified frozen RamseyDrift and Support. No full canonical proof is claimed.

The second transfer theorem addresses every real candidate directly: the original Ramsey roots converge to L if and only if N raised to the reciprocal of H(N) converges to the same L. This version includes L=1 and requires no prior positive lower endpoint from the probabilistic method.

The strict-increase module adds one joined clone to a critical graph and proves R(k+1)>R(k) for every k. The two exact inverse values are H(R(k))=k and H(R(k)−1)=k−1 for k>0. Consequently every cluster point of the true Ramsey root sequence is a cluster point of the extremal-graph inverse-root sequence.

Using the already proven closed-interval theorem for the original normalized logarithm and the exact clone section, RamseyInverseCluster.lean shows equality of the entire cluster sets for the original and inverse-exponential sequences. Both convergence and nonconvergent subsequential behavior are represented in the true extremal graph objective. Strict checks are pending.
