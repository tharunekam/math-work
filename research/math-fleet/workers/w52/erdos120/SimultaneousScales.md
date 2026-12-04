# What universality would force on the sets of surviving scales

For a bounded compact set K and a real pattern A, let S(K,A) be the set of nonzero real numbers t for which some translate of tA lies in K. Suppose A has at least two distinct points and is universal for measurable sets of positive Lebesgue measure. Given any finite family of compact sets K_i of positive measure, any nonzero signed numbers r_i, and any δ>0, there must exist a common real s with 0<s<δ for which r_i s belongs to S(K_i,A) for every i. The translations witnessing these inclusions can be chosen separately.

## Proof

For bounded measurable sets B_1,…,B_m of positive measure there are translations b_2,…,b_m making F=B_1∩(B_2+b_2)∩…∩(B_m+b_m) have positive measure. Indeed Tonelli's theorem applied to the product of their indicators gives

    ∫ |B_1 ∩ (B_2+b_2) ∩ … ∩ (B_m+b_m)| db_2 … db_m = ∏ |B_i|.

If B_i sits in an interval of length L_i, the integrand is supported on a box of measure at most ∏_{i≥2}(L_1+L_i). For any strictly smaller threshold than the product of the measures divided by this quantity, the intersection exceeds that threshold for some translations. Compactness of each B_i makes F compact.

Apply this intersection result to both B=K_i/r_i and its reflection −B for each i. Include also a closed interval of positive length less than δ|a−a′| for two fixed distinct members a,a′ of A. By universality, F contains c+tA with t nonzero. The diameter bound from the extra interval gives |t|<δ. If t>0, transporting the inclusion through copies of K_i/r_i gives the assertion with s=t. If t<0, use the copies of −K_i/r_i to get s=−t. All transports involve only the independent translations already allowed in S(K_i,A).

Thus, if one finds a compact positive-measure K and a finite signed scale pattern such that no sufficiently small common positive rescaling of it belongs to S(K,A), that K together with the translated-intersection construction yields an avoidance witness for A. The intersection need only have positive measure for this criterion. One need not require that all finite dilates of K already overlap at a specified common location. This conclusion quantifies over an entire tail of scale magnitudes; an obstruction seen only on a single fixed octave does not by itself satisfy the hypothesis.
