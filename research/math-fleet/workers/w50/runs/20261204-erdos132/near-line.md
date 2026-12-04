# Rare distances for a set with a collinear core

Let B consist of m≥1 collinear sites in the finite planar set A. Write t=|A∖B| and choose a distance-preserving coordinate on the line. In coordinate order let b₀,…,bₘ₋₁ be its sites. For j≥1 put dⱼ=dist(b₀,bⱼ). These m−1 positive numbers are distinct.

For an unordered pair of B at distance dⱼ, the larger endpoint lies among bⱼ,…,bₘ₋₁. Once it is chosen the other endpoint is uniquely determined by subtraction of dⱼ. Thus at most m−j core pairs realize dⱼ. A circle of radius dⱼ around any outlier meets the supporting line at most twice, so there are at most 2t mixed pairs. If eⱼ is the number of unordered outlier pairs at distance dⱼ, the full multiplicity is at most m−j+2t+eⱼ. In particular dⱼ is rare if j≥t+eⱼ, since |A|=m+t and b₀,bⱼ realize it.

Two explicit bounds follow.

1. Since eⱼ≤t(t−1)/2, at least m−max(1,t(t+1)/2) distances are rare. A lower bound below zero is read as zero.
2. Suppose t≥1 and let b be the number of indices with dⱼ frequent. List those indices as j₁<⋯<j_b. Then jᵢ≥i. Frequency forces e_{jᵢ}≥jᵢ−t+1. The d_{jᵢ} are distinct, so the same unordered outlier pair can occur for only one index. If b≥2t−1, sum the inequalities for i=t,…,2t−1. Their right sides sum to 1+⋯+t=t(t+1)/2. There are only t(t−1)/2 unordered outlier pairs, a strict contradiction. Consequently b≤2t−2 and at least m−2t+1 of the endpoint distances are rare. In the special case t=1 every endpoint length is rare. In fact every length realized within the core has multiplicity at most (m−1)+2=m+1 in A.

The second estimate is an ordinary mathematical proof. The Lean development in progress separately tracks the file and theorem that reach kernel verification. Neither conclusion establishes the unrestricted plane problem.
