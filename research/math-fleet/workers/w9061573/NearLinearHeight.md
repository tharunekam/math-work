## Near-linear height

There is a stronger conclusion for **exact coherent prefixes**. Suppose for each integer j≥1 an integer c_j satisfies c_j ≡ a(q) (mod q) for every q∈D with q≤2^j, and

    limsup_{j→∞} log₂(2+|c_j|)/j ≤ 1.                                (3)

Then B has logarithmic density β. No upper bound on the number of changes in c_j is needed.

For a scale j, use interval (2^{j−1},2^j]. Define L_j to be the minimum of the capped error in (1) over all integer centers. This minimum exists: beyond |r|≥2^{j−1}+1 the cap makes the error equal to one. The comparison-center choice may depend on scale.

Fix 0<η<1/2 and put t=⌊(1−η)j⌋. If a change occurs at some ℓ∈(j,2j] (meaning c_ℓ≠c_{ℓ−1}), then every q∈D with q≤2^j divides the nonzero integer c_ℓ−c_{ℓ−1}. For all sufficiently large j, (3) bounds its absolute value by 2^{3j}. For any δ>0 there is a constant Cδ with τ(n)≤Cδ n^δ. This follows from τ(n)=∏_{p^a∥n}(a+1): for sufficiently large primes p one has a+1≤2^a≤p^{δa}; each of the finitely many remaining primes contributes a bounded value of sup_a (a+1)p^{-δa}. Taking δ=1/16 shows there are O(2^{3j/16}) selected moduli through 2^j. Use r=c_{⌊j/2⌋}. All exceptional q then exceed 2^{⌊j/2⌋}, so their total reciprocal sum is O(2^{−5j/16}). Also |r|/2^{j−1}=2^{−j/2+o(j)}. Thus L_j=o(1), uniformly over this class of scales.

If no change occurs at indices t+1,…,j, then c_j=c_t and use r=c_t. There is no exceptional modulus, and (3) gives |r|/2^{j−1}≤2^{−ηj+o(j)}. Again L_j=o(1).

The scales left over have a latest preceding change k∈(t,j] and no change at any ℓ∈(j,2j]. Thus k≤j<k/(1−η), and the change following k, if there is one, comes after 2j. Distinct k that occur in this description at least double. Indeed, if k<k′ are both such changes and j is attached to k, there are no changes in (k,2j], so k′>2j≥2k. A change k accounts for at most ηk/(1−η)+1 scales. Up to J, the sum of distinct such k is ≤2J and their number is O(log J). The upper natural density of leftover scales is at most 2η/(1−η), and L_j≤1 everywhere. Hence limsup J^{-1}∑_{j≤J}L_j ≤2η/(1−η). Let η→0 and apply the convergence criterion above.

In particular the necessary shape of any coherent counterexample is restrictive: its least signed CRT heights h_j through 2^j must satisfy limsup log₂(2+h_j)/j>1. The argument establishes (3) even in the range h_j = 2^{j+o(j)} where simply using the exact lift in (1) may give unit error on every dyadic scale. It uses the sparsity of the divisors of the difference of two successive lifts, not just small physical displacement.
