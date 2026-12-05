# Uniform secondary Fourier gap on the residue-spread counterexample class

Erdős 241, worker w34, December 5, 2026 UTC. For integer B3 sets A_j⊆[1,N_j] let m_j=|A_j|, F_j(θ)=m_j⁻¹∑_{a∈A_j} exp(2πiaθ), and let ||θ|| mean distance to an integer. Assume N_j→∞, m_j³/N_j→λ≥1, and no residue class of any proper modulus contains more than 4m_j/5 labels. Then

    limsup_j sup_{N_j||θ||≥1/2} |F_j(θ)|
        ≤ [sin(π/9)/(π/9)]^(1/3) < 0.99323.                              (1)

This estimate holds for every such sequence. Together with the residue compression reduction, it suffices for the original Erdős 241 upper bound to prove the coefficient-one inequality on sets satisfying |F(θ)|≤0.994 for all N||θ||≥1/2. The lower bound needed for the exact upstream statement is already proved. This is a written proof of a Fourier restriction, not a proof of the remaining size inequality.

## Characteristic functions of signed triples

Take independent uniform labels X,Y,Z. The integer T=X+Y−Z has phase Fourier magnitude |F_j(θ)|³. It lies in [2−N_j,2N_j−1]. Outside A_j, each possible value has at most two ordered representations; the total probability contributed by the exceptional multiplicity on A_j is O(1/m_j). Hence for each fixed modulus q and each residue, any subsequential spatial limit of the signed law restricted to that residue is bounded by 2 dx/(λq) on [−1,2]. This follows by counting integers in the residue in each spatial interval and passing to the limit. The bound is unchanged by an invertible relabeling of the residues.

If a probability law on the circle has density at most C≥1 relative to Haar probability, the magnitude of its first Fourier coefficient is at most S(C)=sin(π/C)/(π/C). Rotate to make the coefficient real and place density C on the central interval of length 1/C; moving mass into that interval can only increase the cosine integral. The function S is increasing.

Choose frequencies with N_j||θ_j||≥1/2 and a subsequence on which their Fourier magnitudes converge to the limsup in (1). In the totally minor case N_j||kθ_j||→∞ for all positive integers k. The uniform integers in the signed interval have equidistributed phases, by the geometric progression sum at each fixed harmonic. The signed limit is thus dominated by 6/λ times Haar, bounding |F_j|³ in the limit by S(6).

Otherwise pass to a subsequence with θ_j=b/q+u/N_j+o(1/N_j) modulo one for a fixed reduced b/q and a finite real u. This follows by taking a bounded N_j||kθ_j|| subsequence and reducing the resulting fraction. Write r=bt mod q and x=t/N_j for a signed value t. The limiting phase is r/q+u x, and its law is dominated by the projection of the measures 2 dx/(λq) in the q residue channels.

## The three rational cases

If q≥9, add an independent uniform noise in [−1/(2q),1/(2q)]. At each x the q translated intervals tile the circle, so the resulting probability has density at most 6/λ after integrating over [−1,2]. Its first Fourier coefficient is the unperturbed coefficient times sin(π/q)/(π/q). This gives |F|³≤S(6)/S(q)≤S(6)/S(9)<S(9).

If q≤8 and v=q|u|≥1/2, take the unperturbed projection. At a phase coordinate y its density is bounded almost everywhere by (2/(λq|u|)) times the number of pairs (r,k), k integer, for which (y+k−r/q)/u lies in [−1,2]. The numbers k−r/q index q⁻¹ℤ exactly once. Thus there are at most ceil(3v) preimages almost everywhere and the density is at most 2 ceil(3v)/(λv)≤9. The last inequality uses ceil(T)/T≤3/2 for T≥3/2. Endpoints change no density bound. The bathtub bound is S(9).

Finally suppose q≤8 and q|u|<1/2. The case q=1 conflicts with N_j||θ_j||≥1/2. Two independently sampled labels from different residues have limiting phase difference at circular distance at least 1/(2q) from zero; this uses the spatial span one and reduced b/q. The probability of different residues is at least 1/5, since ∑p_r²≤max p_r≤4/5. Therefore the squared limiting amplitude is at most 1−(1−cos(π/8))/5, whose square root is less than S(9)^(1/3).

For explicit comparisons, 3.14<π<22/7 and the alternating Taylor bounds for sine give S(6)/S(9)<0.975, S(9)>0.979 and S(9)^(1/3)<0.99323 (for the last five-digit rounding one can use 3.14159<π<3.14160). Also cos(π/8)=sqrt(2+sqrt 2)/2<0.924, so the small-drift amplitude is below 0.993. These cases prove (1).

To see the sufficiency statement, assume the uniform sharp bound on the 0.994 Fourier-restricted sets. Any residue-spread sequence violating the sharp bound has a subsequence with m³/N→λ>1 by the elementary signed count. Formula (1) puts every sufficiently late member in the Fourier-restricted class, contradicting the violation. The worker's half-interval argument shows that the sharp bound on all residue-spread sets implies the original bound. This use of the spectral gap needs no hypothesis on the unknown numerical value of the global limsup.
