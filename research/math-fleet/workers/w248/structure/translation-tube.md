# Uniform embedded neighborhoods along the translation line

Write α=((3+√13)/2)^(1/4). Let n>2 and k,r≥0 be integers. Assume

    2k+2r+2<n,        (k+2) α^(k+2r+3)<n²−2.

In the integral signed group take every X=±T^k V for V of word length at most r. Reduction is one-to-one on this union (identifying repeated integral points) and preserves the identity distance of every X. The same holds for the corresponding projective union. Inversion or the length-preserving reflection gives the negative direction. Applying the following argument also to every j≤k gives the same conclusion on the entire tube around T^0,...,T^k; collisions across centers are included.

A finite geodesic for the reduction of X lifts to an integral word W of length at most k+r+2. The +2 allows either signed center. Compare its projection with the integral projection of X. The signed representative of K=W V⁻¹ T⁻ᵏ can be chosen congruent to I mod n. It has projective word length at most 2k+2r+2. If K is a nonidentity parabolic in PSL₂(ℤ), it is conjugate to a power t^m with nonzero m divisible by n; cyclically reduced syllable length 2|m| forces projective length at least n. For all other nonidentity possibilities the determinant identity yields |tr K|≥n²−2. But W V⁻¹ has an integral spelling of length at most k+2r+2. Expanding the trace after the final T⁻ᵏ gives |tr K|≤(k+2)α^(k+2r+3). Thus W and X agree projectively. If their signed residues agree then W=X integrally, since the two signs are distinct modulo n. All shortest representatives lift to that unique point, giving the simultaneous injectivity assertion even across different centers. At the tube level this preserves distance from the identity; a pairwise isometry of the tube is not asserted.

At r=0 one can use the sharper sufficient condition

    2k+1<n,          (k+2) α^(k+2)<n²−2.

Indeed it is enough to exclude competing lifted words of length at most k+1. In the integral projective group t^k has length k and any spelling of length k must be t^k using the translation letters alone; the free-product reduced syllable count is 2k. In the integral signed group the negative lift has length k+2: a geodesic of length k would have to be pure translation, and reduction modulo two rules out length k+1 by parity. The short-relation exclusion therefore gives exactly d_Q(t^k)=d_G(T^k)=k and d_G(−T^k)=k+2 in each finite level satisfying the displayed conditions.

Hence the W03 two-cutoff formula has its first index A at least

    (2 log n − log log n)/log α − O(1)

at every modulus. In particular the original and doubled projective sphere sizes are identical at all distances from 3 through this range before the cutoff corrections. This agrees with uniform antipodal growth but controls the signed and projective distances of an entire integral tube, including its two-step signed delay. For any fixed positive c,s satisfying c+2s<2/log α, one may take k=⌊c log n⌋ and r=⌊s log n⌋ for all sufficiently large n. These results are mathematical arguments for the original generators; the global unimodality theorem remains open.
