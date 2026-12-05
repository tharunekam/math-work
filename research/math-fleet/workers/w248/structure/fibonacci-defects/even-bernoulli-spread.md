# Stronger sharp bounds at every even principal level through the true edge factor

Let p_d be the probability of signed radius d for a uniform element of SL₂(Z/n), with n even. Let q=(√5−1)/2 and N=|SL₂(Z/n)|. For every set A of k≥1 distinct original radii,

    Σ_(d∈A) p_d ≤ (1+26/N) L_k,
    L₁=q/2,    L_k=1−q^(k−2)/2 for k≥2.

In particular a peak contains at most (q/2)(N+26) original vertices, and two ranks together contain at most (N+26)/2. The sum of squared radial probabilities is ≤(1+26/N)² q²/2. The variance of the original signed radius satisfies

    Var(D_n) ≥ φ³+1/4−O((log n)²/N).

These improve the corresponding unrestricted constants φ⁻², q³ and φ³. The majorizing probability law for even levels is the convolution of a reversed geometric law and an independent fair Bernoulli. Its top-k sums are exactly L_k. It also supplies the limiting lower bounds for every positive-order Rényi entropy, including Shannon entropy. This describes a necessary spread of the actual unsmoothed signed spheres.

## The factor and its own Fibonacci constraint

The bipartite marking at even levels makes distances from the ends of a marked edge differ by precisely one. The edge-exchanging symmetry yields P_n(z)=(1+z)Q(z), where Q has nonnegative integer coefficients u_j counting the original strict side of the edge. In particular M=Σu=N/2. More importantly these strict-side counts satisfy u_(j+1)≤u_j+u_(j−1) for j≥3, as proved at aedae941adf2aaad7d7efaf37d5c33ef008a02d0. The integral edge sequence starts 1,3,8,12. Thus C_j=u_j+u_(j−1)−u_(j+1)+E_j is nonnegative, with E supported at −1,0,1,2 with masses 1,2,4,1. At large levels this follows from injectivity at radius four; the small even levels are checked from P/(1+z) in the accompanying integer replay. This applies to either marking.

The same nonnegative dual weights t_j as in sharp-radial-spread.md give u_d≤q Σ_(i<d)u_i+8. Put 13 auxiliary geometric units on the negative ranks as in that proof, since 13q≥8. After normalization by M+13, the augmented edge law U has cumulative mass F satisfying F_(j−1)≥q F_j at every j. Its masses on any s ranks sum to at most 1−q^s (with value zero at s=0). Write V for its convolution with a fair Bernoulli on 0,1. The original law p is recovered by conditioning the edge input on being physical, an event of probability M/(M+13). Hence each p(A) is at most (1+26/N)V(A).

## Exact majorization after adding the Bernoulli step

If the k selected ranks form at least two disjoint runs, let m≥2 be the run count. The sets A and A−1 have intersection of size k−m and union of size k+m. Since V(A)=[U(A)+U(A−1)]/2, the preceding arbitrary-set bound yields

    V(A) ≤ 1−(q^(k−m)+q^(k+m))/2 ≤ 1−q^(k−2)/2.

For a single selected rank, V(A) is half the mass of U on two adjacent ranks and is at most (1−q²)/2=q/2. For a contiguous block [a,b] of length k≥2, express the same sum by cumulatives:

    2 V([a,b]) = F_b+F_(b−1)−F_(a−1)−F_(a−2)
      ≤ F_b + (1−q^(k−2)) F_(b−1)
      ≤ (2−q^(k−2)) F_b.

Here F_(a−1)+F_(a−2)≥(q^(k−1)+q^k)F_(b−1)=q^(k−2)F_(b−1). Thus the asserted concentration bounds hold for every augmented V and every finite set.

They are attained simultaneously in the recurrence class: convolve the law Pr(X=−j)=(1−q)q^j for j≥0 with the fair Bernoulli. Its decreasingly sorted masses start q/2, q²/2, q²/2, q³/2, q⁴/2, …, giving the displayed sums. The squared mass is (1+q)q³/2=q²/2. The augmented majorization gives the squared-mass estimate after multiplying by (1+26/N)². For entropy, the auxiliary source has relative mass 26/(N+26) and its Bernoulli convolution has the same comparison law. The binary mixing entropy bounds the correction just as in sharp-radial-spread.md, even though a zero-rank atom can be reached from both sources. For other positive orders use convexity or the subadditivity of x^α when α<1.

## Exact variance transfer and rigidity at the universal lower endpoint

With S_r=Σj^r u_j the corrected edge moments are M+8, S₁+2M+5 and S₂+4S₁+9. The inverse-kernel argument of sharp-radial-spread.md applies with total correction eight, giving Var(u/M)≥φ³−O((log n)²/N). The physical distance is exactly Y+B with Y drawn from u/M and B an independent fair Bernoulli, so its variance equals Var(Y)+1/4. The reversed-geometric edge law realizes equality in the limiting recurrence model, establishing sharpness of this variance bound from these structural inputs.

There is also rigidity in the variance statement. In any tight centered limiting law for a nonnegative bilateral Fibonacci profile normalized to mass one, its defect law C has mean shifted by two and variance exactly four less. The bound on every C atom is q. If the original limiting variance equals φ³, C must attain equality both in E(X−Y)²≥Pr(X≠Y) and in the maximal squared mass q²+(1−q)². Thus C has exactly two adjacent atoms with masses q and 1−q. The order (1−q,q) is impossible: the inverse kernel at the following site gives [q²(1−q)−q²]/√5<0. The remaining order uniquely inverts to the reversed geometric law up to translation. Uniform exponential concentration at the original median justifies taking centered limits and passing the first two moments; for even levels the same tightness holds for Y since D=Y+B and B∈{0,1}. Consequently any subsequence attaining the limiting even variance bound has only translates of the Bernoulli–geometric law as centered limit distributions.

At an odd level each marked edge instead gives P=(1+z)Q_j+H_j with horizontal counts H_j. The same strict-side recurrence holds. For any fixed k and set A of that size one therefore has the localized estimate Σ_(d∈A)g_d ≤ (2ΣQ_j+O(1))L_k + Σ_(d∈A) H_j. The horizontal correction counts just the selected radii. This follows for large n from the same integral initial strict-side counts, and enlarging the constant covers the finitely many remaining levels.
