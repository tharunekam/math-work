# Full upper proportion reformulation

For an increasing enumeration a(0)<a(1)<… of a B₃ set, let G(C,n) count the indices 0≤i<n with a(i)≤C(i+1)³. Universally over all such rows, the assertion that no constant cubic bound exists is equivalent to this statement: for every C,K,N there is n≥N with n>0 and KG(C,n)≤n. Thus at every fixed coefficient the violating ranks have upper natural density one. This reformulation is an equivalence of conjectures.

If for some row KG(C,n)>n for every sufficiently large n, choose the (k+1)st good index i(k). The lower bound on the count gives i(k)<K(k+N+1), including the initial indices. The count just before i(k) equals k, which proves strict monotonicity of the selected indices. The subsequence a(i(k)) retains triple-sum uniqueness and satisfies a(i(k))≤C[K(N+1)]³(k+1)³. Conversely, a uniform cubic ceiling has G(C,n)=n for every n, contradicting the K=2 upper-density condition.

A diagonal choice C=K=t and successively increasing lengths gives a common sequence of prefix lengths along which the proportion of ranks exceeding each fixed cubic coefficient tends to one. The core equivalence is pinned-kernel checked in `finite-packing/CubicPriceFrequency.lean`. Its exact original-signature adapter in `CubicPriceFrequencyUpstream.lean` uses the existing finite prefix compactness equivalence and awaits full upstream-environment verification.
