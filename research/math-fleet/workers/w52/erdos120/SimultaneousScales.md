# What universality would force on the sets of surviving scales

For a bounded compact set K and a real pattern A, let S(K,A) be the set of nonzero real numbers t for which some translate of tA lies in K. Suppose A has at least two distinct points and is universal for measurable sets of positive Lebesgue measure. Given any finite family of compact sets K_i of positive measure, any nonzero signed numbers r_i, and any δ>0, there must exist a common real s with 0<s<δ for which r_i s belongs to S(K_i,A) for every i. The translations witnessing these inclusions can be chosen separately.

## Proof

For bounded measurable sets B_1,…,B_m of positive measure there are translations b_2,…,b_m making F=B_1∩(B_2+b_2)∩…∩(B_m+b_m) have positive measure. Indeed Tonelli's theorem applied to the product of their indicators gives

    ∫ |B_1 ∩ (B_2+b_2) ∩ … ∩ (B_m+b_m)| db_2 … db_m = ∏ |B_i|.

If B_i sits in an interval of length L_i, the integrand is supported on a box of measure at most ∏_{i≥2}(L_1+L_i). For any strictly smaller threshold than the product of the measures divided by this quantity, the intersection exceeds that threshold for some translations. Compactness of each B_i makes F compact.

Apply this intersection result to both B=K_i/r_i and its reflection −B for each i. Include also a closed interval of positive length less than δ|a−a′| for two fixed distinct members a,a′ of A. By universality, F contains c+tA with t nonzero. The diameter bound from the extra interval gives |t|<δ. If t>0, transporting the inclusion through copies of K_i/r_i gives the assertion with s=t. If t<0, use the copies of −K_i/r_i to get s=−t. All transports involve only the independent translations already allowed in S(K_i,A).

Thus, if one finds a compact positive-measure K and a finite signed scale pattern such that no sufficiently small common positive rescaling of it belongs to S(K,A), that K together with the translated-intersection construction yields an avoidance witness for A. The intersection need only have positive measure for this criterion. One need not require that all finite dilates of K already overlap at a specified common location. This conclusion quantifies over an entire tail of scale magnitudes; an obstruction seen only on a single fixed octave does not by itself satisfy the hypothesis.

## An abstract compact spectrum with these finite configurations

The finite-pattern requirement above is compatible with very small gauge measures and zero modified Fourier dimension in ordinary scale coordinates. For this statement take the compact C⊂[1,2] constructed in Lacunary-Affine.md and Lacunary-Fourier.md. For each k, any k multipliers sufficiently close to one send some common y∈C back into C. Every finite measure on the real line with positive polynomial Fourier decay assigns C mass zero. Also C has zero Hausdorff measure for every small-scale gauge h_θ(r)=r exp((log(1/r))^θ), 0<θ<1.

List all finite ordered tuples of positive rational numbers, each infinitely often. Write the nth tuple as (q_1,…,q_k), let t_n=2^(−n)/(1+max_i q_i), and form the block B_n=⋃_i t_n q_i C. The symmetric set S={0}∪⋃_n(B_n∪−B_n) is compact since each block lies within 2^(1−n) of zero. It has zero measure for each stated Hausdorff gauge by countable subadditivity and h_θ(cr)=O_c(h_θ(r)) for each fixed c>0. The inverse image of a polynomially Fourier-decaying probability under any fixed nonconstant affine map still has polynomial Fourier decay, so each block and its reflection have zero probability for every such measure. The singleton {0} is contained in a translate of the nonempty set C and hence also has zero mass. Thus S has zero modified Fourier dimension.

Given any finite nonzero signed reals r_i, approximate the numbers |r_i| by positive rationals q_i closely enough for all |r_i|/q_i to satisfy the common-point property of C. Choose y∈C with (|r_i|/q_i)y∈C for all i. Whenever this tuple reappears, s_n=t_n y tends to zero and all r_i s_n lie in S at once. Therefore even all finite signed multiplicative patterns, realized arbitrarily near zero, are consistent with these ordinary-scale thinness estimates for an abstract closed spectrum. This construction makes no assertion that S actually occurs as the surviving scale set of a real pattern inside a positive-measure witness.
