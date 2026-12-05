# The copy cost of smoothing many carry directions

Suppose the carry corrections in a digit transfer include the independent coordinate steps e₁,…,e_d. Let F be any finite nonempty set of padding vectors in ℤᵈ, with one copy for each vector. To bound every single-step carry by discarding at most an ε fraction of the copies, this argument needs

    |F ∖ (F+eᵢ)| ≤ ε|F|    for every i.

Deleting coordinate i projects F onto πᵢ(F). Above every projected point the fiber is a nonempty finite subset of ℤ. Its smallest element has no predecessor in that fiber and is therefore counted in F ∖ (F+eᵢ). Consequently |πᵢ(F)|≤ε|F|. The discrete Loomis–Whitney projection inequality gives

    |F|^(d−1) ≤ ∏ᵢ |πᵢ(F)| ≤ (ε|F|)^d,    hence    |F| ≥ ε^(−d).

This lower bound applies to every shape of F, including nonrectangular choices. For a copy transfer in which each copy multiplies the mean row mass by the number of copies in aggregate (mean equal to |F| times a base intensity at least one), a target of order log N allows O(log N) copies. It follows that d log(1/ε)≤log log N+O(1). In a fixed-characteristic model with d proportional to log N/log p, even a fixed ε<1 violates this bound for all sufficiently large N. A transfer that estimates the actual carry-conditioned representations can bypass the premise of discarding a uniform boundary in every direction.

The finite-set projection inequality is the Loomis–Whitney inequality, obtained in this form by thickening each lattice point to its unit cube. L. H. Loomis and H. Whitney, *An inequality related to the isoperimetric inequality* (1949). https://doi.org/10.1090/S0002-9904-1949-09320-5
