# Inverse extremal graph formulation of Erdős 77

Let H(N) be the minimum, over simple graphs G on N vertices, of max(cliqueNum(G),cliqueNum(complement G)). Equivalently k≤H(N) if and only if R(k)≤N. RamseyOrderInverse.lean constructs H from the first cutoff, proves this adjunction, and exhibits an actual extremizing graph for every N.

The proposed transfer is that R(k)^(1/k) tends to a specified L>1 exactly when H(N)/log N tends to 1/log L. Forward, R(H(N))≤N<R(H(N)+1) sandwiches log N/H(N). Reverse, H(R(k)−1)<k≤H(R(k)) sandwiches log R(k)/k; replacing log(R(k)−1) by log R(k) costs at most log 2 once R(k)≥2. The integer inverse handles any plateau of the threshold function. This reformulates the original unknown value as the growth constant for the smallest maximal homogeneous clique in an arbitrarily colored N-vertex complete graph. It does not determine that constant or prove convergence.

The finite and analytic source checks are staged for a fresh strict check against the already verified frozen RamseyDrift and Support. No full canonical proof is claimed.
