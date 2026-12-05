# Exact mixture of truncated integral balls and an independent geometric summand

Let s₀,s₁,s₂=1,4,11 and s_j=4F_(j+2) for j≥3 be the true signed integral sphere sequence. Let g_j be the original finite signed sphere sequence at any n≥2, including zeros after its diameter. The entire finite sphere polynomial is a unique convex combination of the integral ball truncations:

    P_n(z)=Σ_(k≥0) w_k (s₀+s₁ z+···+s_k z^k),      w_k≥0,   Σw_k=1.

The weights have an exact formula, w_k=g_k/s_k−g_(k+1)/s_(k+1). Apart from zeros in the initial injective segment they are strictly positive at every index from the first lost layer onward while g_k is positive (for k≥3). This follows from the sharp adjacent result and its strict form at e2fd9c27c0116ddcdb376c1cb6a9da0801033fc2 and 2741af0dbefac355d9ad0ae64ad8ae917ef9adca. The first three ratios also obey this normalization: at n>32 the radius-four integer ball injects entrywise, and the three remaining comparisons at each n≤32 follow by exact finite enumeration in the accompanying census. Thus g_j/s_j decreases from one to zero. Telescoping proves the formula, including uniqueness. It also gives an exact probabilistic representation of the original uniform distance: first select K with probability w_k |B∞(k)|/N and then take a uniform element of the actual integral ball B∞(K), recording its radius. Here N=|SL₂(Z/n)|.

## An explicit universal geometric deconvolution correction

Let q=(√5−1)/2, φ=1/q and let G≥0 have mass (1−q)q^j at j. There exists an integer Y_n independent of G such that the total variation distance between Y_n−G and the uniform signed distance D_n is at most

    4φ³/(N+4φ³).

In fact their laws satisfy an exact identity with the same auxiliary probability η at every level:

    Law(Y_n−G) = [N Law(D_n) + 4φ³ η]/(N+4φ³).

To construct it, extend g,s by zero on negative indices and put A_j=g_j−qg_(j+1). Define e_j=max(0,q s_(j+1)−s_j). Because g_j/s_j is nonincreasing and g_j≤s_j, A_j+e_j≥0 for every integer j, including j=−1. The nonzero e values at −1,0,1,2 are q,4q−1,11q−4,20q−11. At even j≥4 they are 4q^(j+3), and otherwise they vanish. Using q²=1−q gives

    Σe=36q−16+4q⁷/(1−q²)=4φ.

Choose Y_n with masses (A_j+e_j)/((1−q)N+4φ); these are nonnegative and sum to one. The summation identity Σ_(k≥0) q^k A_(j+k)=g_j follows by telescoping, so convolution with −G proves the exact formula. Here η is the law of E−G for E independent with masses e_j/(4φ). This also gives the stated total variation bound. Alternatively, a finite-support mixing law follows by normalizing the positive part of A, with error ≤4φ³/N.

## Residue classes, frequencies and subsequential distributions

Every fixed congruence class of the *distance itself* receives positive mass uniformly for large n. For any k distinct residues R modulo m≥2,

    Pr(D_n mod m∈R) ≤ (1−q^k)/(1−q^m) + 4φ³/(N+4φ³).

The corresponding lower bound follows by applying this to the complement. Indeed the wrapped geometric law has decreasing masses (1−q)q^j/(1−q^m), and the convolution with any independent integer is a mixture of translations. This bound allows arbitrary sets of residues and every pair of integers 1≤k≤m. For any real θ the stronger pointwise characteristic-function inequality is

    |E exp(iθD_n)| ≤ (1+8φ³/N) (1−q)/|1−q exp(−iθ)|.

Here A has signed total mass (1−q)N and negative mass ≤4φ. Taking the Fourier transform of the exact telescoping identity gives the claimed factor. At θ=π the limiting upper bound on absolute parity bias is q³. Even principal levels have exact parity balance by the group marking.

For any centered subsequential weak limit of the original distances, the deconvolution is exact without correction: the limit has the law Y−G with Y independent of the same backward geometric summand. To see this directly, center by an integer median. The pointwise limit p obeys p_j−q p_(j+1)≥0, since the negative correction e_j/N tends to zero uniformly. Thus (p_j−q p_(j+1))/(1−q) is the required probability law. The uniform expansion concentration controls tightness and moments. It follows in particular that the sharp recurrence-level lower variance φ³ is attained in a limiting distribution only if Y is constant. The distance distribution can still be a mixture with multiple local peaks. In terms of the finite cutoff law w, a fall followed by a rise would require that its conditional probability of ending at the present radius cross the exact threshold 1−s_d/s_(d+1) first upwards and later downwards.
