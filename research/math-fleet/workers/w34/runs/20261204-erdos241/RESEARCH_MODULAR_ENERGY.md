# Erdős 241: joint modular energy bound with a finite error term

Date: 2026-12-04. Worker w34. This is a written research proof and a conditional restriction on integer B3 sets. It is not a proof of Erdos241.erdos_241 and makes no novelty claim. Only the scalar algebra lemma identified at the end is submitted to the development Lean checker at this checkpoint.

## 1. Definitions and scalar constant

Let A⊂[1,N]∩ℤ be a B3 set with repetitions allowed, and m=|A|≥2. For an integer Q≥1, set G=ℤ/Qℤ, m_r=|{a∈A:a≡r mod Q}| and ρ_r=m_r/m. Let

E_Q(A)=#{(a,b,c,d)∈A⁴:a+b≡c+d mod Q},
E₄(ρ)=Σ_s(ρ*ρ)(s)²=E_Q(A)/m⁴,
E₂(ρ)=Σ_rρ_r².

Convolution on the finite group is unnormalized. Define c_* to be the infimum of ||γ*γ||₂² over probability measures γ supported on [0,1], allowing infinite energy. Cauchy–Schwarz on the length-two support gives c_*≥1/2; the uniform probability measure gives c_*≤2/3.

This measure infimum equals the infimum over nonnegative probability densities. To see the nontrivial direction, smooth a finite-energy measure by an approximate identity, then rescale its slightly enlarged support back to [0,1]. Fourier dominated convergence gives convergence of the energies, and the rescaling factor tends to one. Consequently c_* is the usual length-one autoconvolution constant, denoted μ₂² or ν₂² in the cited literature.

## 2. Exact tensorization for prescribed residue masses

Let f_r, r∈G, be nonnegative finite measures supported in a common interval of length L>0, with masses ρ_r and Σ_rρ_r=1. Define

E_G(f)=Σ_s ||Σ_{r+t=s} f_r*f_t||₂².

Then

E_G(f) ≥ (c_*/L) E₄(ρ).                                             (T)

Equality is attained by taking every f_r=ρ_rγ_L for a scalar minimizing probability measure γ_L on the same interval.

### Proof

First take L=1. With Fourier transform γ̂(ξ)=∫exp(−2πiξx)dγ(x), scalar energy is ∫|γ̂|⁴. Probability measures on [0,1] are weakly compact. Their Fourier transforms converge pointwise under weak convergence, so Fatou makes the energy lower semicontinuous. Since the uniform measure has finite energy, a finite-energy minimizer γ exists with energy c_*.

For any nonnegative measure ν supported on [0,1], of mass b and finite scalar energy, differentiating the energy of (1−t)γ+tν/b at t=0+ gives

T_γ(ν):=Re∫|γ̂|² γ̂ overline(ν̂) ≥ b c_*.

For b=0 the statement is immediate. Hölder justifies both the pairing and the directional derivative; no pointwise evaluation of a density on a singular measure is used.

Finite-group Plancherel expresses the joint energy as

E_G(f)=(1/Q)Σ_χ ∫|Σ_r χ(r) f̂_r|⁴.

This is convex in the vector of measures. At f⁰_r=ρ_rγ, its directional derivative toward f equals

4Σ_r C_r [T_γ(f_r)−ρ_r c_*],
C_r=(ρ*ρ*tildeρ)(r)≥0.

Every summand is nonnegative, so convexity shows that f⁰ is a global minimizer. Its energy is c_*E₄(ρ). If a competitor has finite joint energy, each component has finite scalar energy: the nonnegative measure f_r*f_r is dominated by the joint convolution component at 2r, whose density is in L². Competitors of infinite energy need no argument. Translation and dilation give (T).

## 3. A finite inequality for the actual set A

Let g_A(n)=#{(a,b,c)∈A³:a+b−c=n}. B3 uniqueness and cancellation give

g_A(n)=2m−1 for n∈A, and g_A(n)≤2 for n∉A.

Thus g_A≤2+(2m−3)1_A, where the extra coefficient is nonnegative because m≥2.

Take a positive integer H divisible by Q, and set

κ_H=H⁻¹1_[0,H],
f_r=m⁻¹Σ_{a∈A_r} κ_H(·−a),
η_H=κ_H*κ_H*tildeκ_H,
K_H=κ_H*κ_H*tildeκ_H*tildeκ_H.

The Q-periodization of κ_H is 1/Q almost everywhere because H/Q is an integer. Convolution by probability kernels therefore gives

Σ_{n≡r mod Q} η_H(x−n)=1/Q.

The endpoint convention for κ_H does not affect these density identities. Also K_H is the autocorrelation of κ_H*κ_H, so Cauchy–Schwarz gives

0≤K_H(x)≤K_H(0)=||κ_H*κ_H||₂²=2/(3H).

The joint signed triple density equals

h_r=m⁻³Σ_{n≡r mod Q} g_A(n)η_H(·−n).

Integrate the signed-triple bound against f_r and sum over r. Tonelli and the convolution identities give

E_G(f)
 =Σ_r∫h_r f_r
 ≤2/(Qm³)+(2m−3)m⁻⁴Σ_{a,d∈A; a≡d mod Q}K_H(a−d)
 ≤2/(Qm³)+[2(2m−3)/(3Hm²)]E₂(ρ).

All f_r are supported in an interval of length at most N+H. Combining this upper bound with (T) proves the wholly finite inequality

c_* [m³Q/(N+H)] E₄(ρ)
 ≤2+[2Qm(2m−3)/(3H)]E₂(ρ).                                       (F)

There is no asymptotic or positive-density hypothesis in (F).

## 4. Uniform growing-modulus error

Assume Qm≤N. Put

ε=(Qm/N)^(1/4),    Y²=Q E_Q(A)/(Nm),

with Y≥0, and choose H=Q⌈Nε/Q⌉. Then

H≥Nε,
H/N≤ε+Q/N=ε+ε⁴/m≤3ε/2,
sqrt(QmN)/H≤ε.

The identity E₄(ρ)=Σ_t(ρ*tildeρ)(t)² implies E₄(ρ)≥E₂(ρ)² by taking its zero-difference term. Using this, 2m−3≤2m, and (F), we obtain

[c_*N/(N+H)]Y²≤2+(4/3)[sqrt(QmN)/H]Y.

Hence

c_*Y²≤(1+3ε/2)(2+4εY/3).                                        (Q)

The following elementary calculation makes the error explicit. Since 0≤ε≤1 and c_*≥1/2, (Q) implies Y²≤10+(20/3)Y, so Y≤8. Using ε²≤ε then gives

c_*Y²≤2+(89/3)ε.

Dividing by c_*≥1/2 yields

Q E_Q(A)/(Nm) ≤ 2/c_*+(178/3)ε ≤ 2/c_*+60ε.                       (G)

Thus Q may vary with N and A as long as Qm/N→0. No assumption that m³/N is bounded below is needed.

## 5. Fixed profiles and occupancy consequence

For fixed Q, suppose N_j→∞, m_j³/N_j→Λ>0, and residue proportions converge to ρ along a sequence of B3 sets. These hypotheses imply m_j→∞ and Qm_j/N_j→0. Then (G) gives

Λ Q E₄(ρ)≤2/c_*.

There is also a weak-measure proof: the empirical residue components μ_r on [0,1] satisfy the limiting signed-triple measure bound

(μ*μ*tildeμ)_r ≤ [2/(ΛQ)] dx.

After passing to a jointly weakly convergent subsequence of the empirical components, this follows by testing against compactly supported continuous nonnegative functions and using residue-class Riemann sums; the exceptional A-term has total mass O(1/m). To use that cap in an energy inequality, first smooth all components by a common nonnegative smooth probability density supported in [−δ,δ]. The cap survives, while (T) applies on an interval of length 1+2δ. Let δ tend to zero. Integrating an a.e. cap directly against a possibly singular μ_r would leave a gap, so that shortcut is not used.

Let k=|A mod Q|. Counting the two trivial ordered-pair matchings gives

E₄(ρ)≥2(Σρ_r²)²−Σρ_r⁴≥2/k²−1/k³.                               (P)

For the second inequality, the quartic Φ(x)=2(Σx_i²)²−Σx_i⁴ is convex and symmetric, since

Φ(x)=½·2^(−k)Σ_{σ∈{−1,1}^k}(Σ_iσ_i x_i)^4
     +½(Σ_i x_i²)².

Both terms are convex. Averaging the probability vector over all coordinate permutations and applying Jensen gives Φ(ρ)≥Φ(1/k,…,1/k).

Combining (P) and (G),

(m³/N)Q(2/k²−1/k³)≤2/c_*+60(Qm/N)^(1/4),

or equivalently,

m³/N ≤ [k²/(c_*Q)]
        [1+30c_*(Qm/N)^(1/4)]/[1−1/(2k)].                         (O)

Therefore Qm/N→0, k→∞, and limsup k²/Q≤c_* are sufficient for the desired limsup m³/N≤1. This modular occupancy condition is an extra hypothesis; it has not been proved for arbitrary B3 sets.

## 6. Relation to current primary literature

Hisatsuga, Miyazaki and Pohoata, “On ill-distributed B3 and B4 sets,” arXiv:2611.03609, Proposition 2.1, gives a product lower bound for squarefree Q:
Q E₄(ρ)≥Π_{p|Q}[1+(p/|A mod p|−1)²/(p−1)].
Their Theorem 1.1 treats a fixed prime family with divergent reciprocal sum and a fixed omitted proportion. Combining that product with (G) gives a spatial/residue tradeoff and recovers the little-o conclusion by first fixing Q, taking N→∞, then enlarging Q.
https://arxiv.org/pdf/2611.03609

For numerical context, White's autoconvolution work gives the coefficient through 2/c_*. Rechnitzer's 2026 Theorem 1 rigorously refines the scalar constant to 128 common decimal digits, beginning 0.5746396071515195927…. That improves the numerical value of the existing bound, not the required leading coefficient one. No such numerical calculation is assumed by the Lean algebra lemma.
https://arxiv.org/pdf/2602.07292

## 7. The remaining unconditional gap

Uniform residue profiles have Q E₄(ρ)=1 and permit the existing constant 2/c_*. Taking Q≈m²/c_* makes k≤m imply k²/Q≤c_* automatically, but then Qm/N≈(m³/N)/c_*, so the small-error hypothesis fails for positive density. This is not an argument for the root theorem.

There is an exact obstruction at the critical scale. Suppose reduction A→ℤ/Qℤ is injective and its image is a B2 set. For any common smoothing probability kernel κ with finite ||κ*κ||₂², every congruent pair equality is then a trivial matching with zero integer displacement. Consequently

E_G(f)=(2m²−m)m⁻⁴ ||κ*κ||₂².

This energy has no dependence on the spread of A. A kernel supported on length H satisfies ||κ*κ||₂²≥c_*/H, so tensorization's comparison with c_*/(N+H) is automatically weaker. The diagonal exceptional term in the signed-triple upper bound is exactly (2m−3)m⁻³||κ*κ||₂², asymptotically the entire leading joint energy. Optimizing the smoothing kernel alone does not remove it. This is a barrier for the argument under a modular Sidon profile, not a construction violating Erdős 241.

The next mathematical requirement is either an occupancy theorem at a sufficiently smaller modulus or an improvement at the critical scale that uses further B3 compatibility beyond this joint energy.

## Lean scope

W34ModularAlgebra.quadratic_smoothing_envelope formalizes only the algebraic implication (Q)⇒(G), for real variables c≥1/2, 0≤ε≤1, Y≥0. Its analytic premise is an explicit hypothesis. The tensorization, smoothing, periodization, and occupancy arguments above are written proofs and have not yet been formalized in Lean. The root statement and root status are unchanged.
