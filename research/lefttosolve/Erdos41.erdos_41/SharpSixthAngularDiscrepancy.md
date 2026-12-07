# Primitive signed discrepancies and the exact sixth-order angular length

For an ordinary B_h row and prescribed integer d, consider the signed 2h-site role records at d, with h positive and h negative slots, for which no positive site equals any negative site. Repeats on either single side are allowed. Let f_j≥0 be coefficient arrays on the row, rearranged separately when defining their weak ℓ² norms ||f||_(2,∞)=sup_i √i f*(i). Then the sum of the products ∏f_j(a_j) over all these records is at most

    C_h ∏_(j∈U) ||f_j||_(2,∞) · ∏_(j∉U) ||f_j||₂                      (1)

for every set U of 2h−2 slots. The inequality is pointwise in the discrepancy, with no geometric hypothesis and no row-length constant. For h=3 it gives four weak factors and two strong ones. A single rank-harmonic anchor gains its full 1/√L weak coefficient factor against any five ℓ²-unit partners on these primitive configurations. An exactly cancelled site can instead contribute a full ℓ² inner product, so it has to be removed or handled independently.

## Proof of (1)

Fix any h positions of such a record. The remaining h variables satisfy a signed equation at a known target with fixed signs, with disjoint sign supports. For two possible ordered completions, cross-add their negative multisets. The result is an equality of h elementary positive summands on each side (the numbers of slots of the two signs are the same in the two completions). B_h gives the same signed multisets, since within each completion the positive and the negative supports are disjoint. Thus there are at most h! ordered completions, including when unfilled slots all have one sign.

Divide each input's coefficient sites into magnitude-rank bins [2^k,2^(k+1)), k≥0, sorting each role separately. A bin contains at most 2^k possible sites. Its largest coefficient is 2^(−k/2)u_(j,k) where ||u_j||∞≤||f_j||_(2,∞) and ||u_j||₂≤C||f_j||₂: for k≥1 the preceding bin contains 2^(k−1) entries at least as large, handling k=0 separately. Fix one dyadic bin per slot and sort their indices k₁≤…≤k_(2h). By fixing the h slots in the smallest bins first, the weighted count on this box is at most

    h! ∏_j u_(j,k_j) · 2^(−(Σ_(i>h)k_i−Σ_(i≤h)k_i)/2).

The exponent difference is at least k_(2h)−k₁; more precisely the coefficients of the successive nonnegative gaps are 1,2,…,h,…,2,1. At fixed offsets relative to the smallest index, sum over its common shift. Cauchy–Schwarz in the two chosen strong roles and sup bounds on the rest give the right-hand norm product. Summing over offsets costs a finite h-dependent factor since configurations of a given maximal offset grow only polynomially. This proves (1). It is a uniform finite multilinear discrepancy estimate; in particular it also sums over any prescribed finite set of discrepancies with the cardinality factor.

## W₆ threshold

Use the hypotheses and notation of [SharpConditionalRankBrownian.md](SharpConditionalRankBrownian.md): a true B₃ positive integer row with a_i≤D i³, harmonic rank window M<i≤N, L=Σ1/i→∞ and L=o(M), weights c_i=(iL)^(−1/2). For θ uniform on any translated interval of length ℓ, the paths converge uniformly in center to proper complex Brownian motion in W₆ (uniform path norm) if and only if

    ℓ L² → ∞.                                                         (2)

Uniform W₆ convergence even of just the endpoint forces (2). Compare the distinct exact W₄ condition ℓ M L²→∞. At ℓ=L^(−2), for instance, a cubic-capped row would have uniform conditional W₄ path convergence and a failure of uniform sixth-moment integrability. This is a necessary property of any putative counterexample at every finite cubic cap.

Indeed, ||c||₂=1, ||c||_(2,∞)≤L^(−1/2). Thus (1) bounds the absolute primitive sixth-order coefficient at any nonzero discrepancy by C/L². For a nonprimitive tuple cancel one equal pair in one of nine possible role choices. Its squared coefficient sums to one; the remaining primitive four-site discrepancy costs ≤2Σc_i⁴≤C/(M L²), since fixing one coordinate leaves a proper signed triple. If there is a second cancelled pair, the remaining nonzero directed difference has at most one realization by B₂ and contributes at most 1/(M L). Consequently the whole sixth Fourier coefficient at a nonzero discrepancy is O(1/L²) when L=o(M), uniformly in its integer value. This remains an absolute-product bound under phases or bounded coordinate multipliers. The sum of these same bounds over disjoint consecutive subblocks, each with all six variables confined to that subblock, is still bounded by the full-array estimate because the underlying weighted tuple sets are disjoint.

For any bandlimited probability weight w with Fourier support in [−H,H], its Fourier coefficients have modulus at most one. Hence the difference between the conditional and full-circle sixth moments of the endpoint, or of a fixed partial block, is O(H/L²). In particular H=o(L²) gives the Gaussian sixth moment at each fixed grid time, since full-circle B₃ six-slot pairings give 6v³+o(1) for a block with energy v and maximal individual coefficient tending to zero. The fourth-moment paper already gives the weak Gaussian grid law under bandlimited kernels of the required type: in its notation H=o(ML²), (1) there holds, and translations cause no change in the bounds.

Here is the full path argument. Let q be a Dirichlet polynomial of bandwidth H normalized in Lebesgue L⁶ instead of L⁴. Its sixth power w=|q|⁶ integrates to one, has bandwidth O(H), and is |p|² with p=q³. The first paper's scalar proof therefore gives the weak grid law. The probability weights |q|⁶ are approximate identities on angular length 1/H as before; the Dirichlet kernel bound and central lower estimate yield mass O(t^(−5)) beyond t/H. By Carleson–Hunt in L⁶ and the same frequency-boundary computation, the conditional L⁶ norm of the maximal partial sum on I is at most C times the conditional L⁶ norm of its terminal sum, plus O(H^(1/3)/√(ML)), uniformly in the interval I and translate of q. This boundary error tends to zero when H=o(L²) and L=o(M). For any fixed grid partition of the energy clock into K cells the sum of their *conditional* terminal sixth moments is at most

    6 Σ_I v_I³ + O(H/L²) + o(1) = O(K^(−2)) + o(1).

The error has no K factor for disjoint complete blocks by the positive absolute bound above; either way K is fixed when taking the window limit. Fractional endpoint sites cost o(1) on any fixed grid. Thus the sixth mean error of grid interpolation tends to zero on successively finer grids. At a fixed grid conditional sixth-moment convergence and the weak Gaussian joint law imply uniform integrability at every grid coordinate. These facts give uniform W₆ convergence for the bandlimited kernels. With (2), choose H so Hℓ→∞ and H=o(L²). The enlarged-interval mixture and domination argument from the fourth-moment paper gives the same conclusion on uniform intervals, including uniform integrability of sixth path suprema.

## Necessity from all the rank octaves simultaneously

Suppose ℓ L²≤C on a subsequence. Put T=floor(min(L²,1/(2ℓ))), comparable to L² on this subsequence, and choose an integer B comparable to M³ and at least 8M³. Let w be the normalized mixture of length-ℓ intervals with centers sampled from the Fejér probability of bandwidth T at zero. It satisfies ||w||∞≤T, and its Fourier coefficients are nonnegative, bounded below by an absolute constant on |u|≤T/2. Therefore with k_B=|Σ_(j<B)e(jθ)/B|²,

    ∫ w k_B ≤ T/B→0,    (w k_B)_hat(d) ≥ cT/B  for |d|≤B/2.           (3)

The second assertion follows by convolution of the Fourier coefficients, using T=o(B). All coefficients outside the indicated range remain nonnegative.

There are ≫L full disjoint rank octaves n<i≤2n in the window (start at M and repeatedly double). Their ordered triple-sum records are supported in [0,24D n³]. Partition this interval into at most C_D n³/B consecutive bins of diameter ≤B/2; here n≥M and B≍M³, so enlarging the constant covers the first octave. The n³ ordered triples, by Cauchy on the bin counts, yield ≫_D B n³ ordered pairs of triples of output difference ≤B/2. Every such six-slot product has harmonic weight ≥(2nL)^(−3). Distinct octaves give disjoint sets of records. Altogether the weight of six-tuples in the indicated difference window is therefore ≫_D B/L², with no sign cancellation in the full Fourier expansion. Equations (3) imply

    ∫ w k_B |F|⁶ ≥ c_D T/L² ≥ c_(D,C)>0.

Uniform W₆ Gaussianity over the interval centers would make sixth endpoint powers uniformly integrable under their mixtures. This contradicts (3). The necessity uses a sum of contributions from all rank octaves, which is one full factor L larger than the one-octave lower estimate. In particular the pointwise O(1/L²) discrepancy bound has the correct average order on this genuine integer range in every hypothetical cubic-capped row: averaging over d and removing d=0 (whose entire weighted mass is at most 6) gives a nonzero d with mass ≫_D 1/L², since B/L²→∞. Shared-site nonzero contributions are o(1/L²) per d when L=o(M); thus this sharpness also concerns the primitive six-site estimate, allowing repeats within one side.


## Exact finite checks

[PrimitiveSignedCompletion.lean](PrimitiveSignedCompletion.lean) proves the all-order fixed-slot statement, allowing repetitions within a sign. The conclusion is literal equality for sorted positive and negative lists. [The native verifier](verify_primitive_completion_angles.py) tests every choice of fixed slots in three finite rows, checks translated Fourier projections at four exact angular centers, and checks both endpoints of the signed frequency range in the positive kernel estimate. The exact counts and rational lower bound appear in [the native receipt](receipts/primitive-completion-angle.json). The analytic conditional convergence claims above use the written proofs.
