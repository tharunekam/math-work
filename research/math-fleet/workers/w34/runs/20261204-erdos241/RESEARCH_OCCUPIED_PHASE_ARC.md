# An occupied phase arc forces a bounded rational frequency

Worker w34, Erdős 241. A single arc containing a positive proportion of an integer B3 set yields a stronger form of the Fourier-peak inverse theorem. The proof counts integers directly and gives a dichotomy for all weak phase limits, including ones whose first Fourier coefficient vanishes.

## A finite counting lemma for a rotation

Let T be a set of at least αN integers in a real interval of length at most 3N, all with ||tθ−β||≤3δ. Assume 0<α≤3, 0<δ≤α/144 and N≥max(2/α,48/α²). There is a reduced rational b/q modulo one with

    1≤q≤6/α,          N||θ−b/q|| ≤ 24δ/α.                             (1)

In increasing order, two consecutive elements of T have a positive gap k≤3N/(|T|−1)≤6/α. Put ζ=||kθ||≤6δ and round kθ to the integer b₀. If ζ=0, reduce b₀/k and the claim follows. Otherwise count T by residues modulo k. In each residue the integers have indices running through an interval of length at most 3N/k. Their phases advance by ±ζ per unit index. The admissible indices lie in at most 3Nζ/k+2 real intervals of length 6δ/ζ: the relevant integer translates of the target have centers in an interval of length at most 3Nζ/k+6δ, and 6δ≤1. Each index interval contains at most 6δ/ζ+1 integers. Summing over the k residues gives

    αN ≤ |T| ≤ (3Nζ+2k)(6δ/ζ+1) ≤ 36Nδ+12kδ/ζ+2k.

Here 36Nδ≤αN/4 and 2k≤αN/4. Hence Nζ/k≤24δ/α. Reducing b₀/k preserves the rational point and can only decrease its denominator. For δ=0 the positive gap already gives a rational frequency exactly.

## The B3 application and its constants

Let A⊆[1,N] be B3, m³≥λ₀N. Suppose at least pm labels, 0<p≤1, satisfy ||aθ−β||≤δ. Write D for these labels and k for their number. The signed support T=D+D−D lies in an interval of length at most 3N, and every t∈T satisfies ||tθ−β||≤3δ. The exact B3 signed support identity gives

    2|T| = k³−k²+2k ≥ k³/2.

In particular |T|≥αN with α=λ₀p³/4. Whenever the hypotheses above on N and δ hold, (1) applies with that explicit α. The finite computation also forces α≤3 under these hypotheses. As δ→0, this single-arc conclusion applies independently of the phase behavior of the labels outside D.

For |F(θ)|≥1−ε use δ=sqrt(ε) and p=7/8, as follows from E|e(aθ)−e(β)|²≤2ε and the elementary chord bound. Then q≤36/λ₀ and N||θ−b/q||≤144 sqrt(ε)/λ₀. The squared-distance estimate for qth roots in RESEARCH_FOURIER_PEAK_INVERSE.md now gives an exceptional residue fraction at most q²[1+2π²(144/λ₀)²]ε. These constants improve the first proof's drift and residue bounds, and the near-unit rationality conclusion is a special case of a statement about the full distribution of phases.

## All atomic phase limits are supported on a finite subgroup

Suppose N_j→∞, m_j³/N_j→λ>0, and the empirical probabilities of aθ_j on the circle converge weakly to ν. If ν has an atom of mass p>0, there is, on a subsequence, a fixed reduced b/q with

    N_j||θ_j−b/q|| → 0,          supp ν ⊆ (1/q)ℤ/ℤ.                    (2)

In fact the distance times N_j to a fixed FINITE list of rationals tends to zero along the original sequence. To see this, choose open arcs shrinking to the atom, then a slowly decreasing sequence of radii δ_j→0 on which at least (p/2)m_j labels occupy the corresponding arc. This follows by Portmanteau and a diagonal choice. Apply the finite lemma with λ₀=λ/2 and occupancy p/2. Its denominator bound is fixed, and its scaled approximation error tends to zero. Passing to a constant rational subsequence gives (2). Every label then has phase o(1) from its rational phase uniformly across the whole interval, proving the support claim. For the chosen b/q, the masses of all q roots equal the limiting proportions in their corresponding residue classes (after using the inverse of b modulo q). If a mass there is u>0, restriction to that residue class and affine compression give qλu³≤Λ.

Thus every phase limit at positive cubic density is either nonatomic or supported on finitely many roots of unity. In particular there is no mixture of a nonzero atomic part with a continuous part, and no countably infinite atomic phase limit. Conversely, when (2) holds for the frequencies, every limiting phase measure is supported on those q roots, with precisely the residue weights of the labels. This result accommodates arbitrary varying real frequencies and does not assume a Fourier energy equality.
