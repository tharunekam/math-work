# Linear prime-support lower bound for multiplicatively structured sets

**Theorem.** Fix an integer d≥1 and a real C≥1. Let A consist of n distinct positive rational numbers represented by points of a box

    { λ ∏_{i=1}^d r_i^{e_i} : 0≤e_i<L_i },

where λ,r_i are positive rationals, the side lengths are positive integers, and the volume V=∏L_i satisfies V≤Cn. No properness or multiplicative independence is needed. There exists c_{d,C}>0 such that, for all sufficiently large n, the set of primes dividing u+v for at least one reduced ratio x/y=u/v, x≠y in A, has cardinality at least c_{d,C}n. Thus every integral common scaling of A has at least c_{d,C}n distinct prime divisors in its restricted pair sums.

In particular, for fixed K, every finite A⊂Q_{>0} of sufficiently large cardinality n with |A·A|≤Kn satisfies this conclusion with a K-dependent constant. The multiplicative group Q_{>0} is torsion-free, so the finite subgroup in the abelian Freiman theorem is trivial and the enclosing coset progression is a multiplicative progression of bounded rank and volume ratio. Reference: B. Green and I. Z. Ruzsa, “Freiman's theorem in an arbitrary abelian group,” J. London Math. Soc. 75 (2007), 163–175, https://doi.org/10.1112/jlms/jdl021 and https://arxiv.org/abs/math/0505198 .

**Proof.** Write h(u/v)=log max(u,v) for positive relatively prime integers u,v. This height satisfies h(z^{-1})=h(z), h(zw)≤h(z)+h(w) and h(z^a)=|a|h(z) for integral a. In particular h(x/y)≤h(x/z)+h(y/z). Select one distinct cell e for each represented element and write E for the selected cells.

We can discard sides shorter than an arbitrarily large fixed bound M(d,C) at the cost of a constant fraction of the elements: slice along all short coordinates and retain a largest slice, with n'≥n/M^d. If the product of the short side lengths is B, then n'≥n/B and the remaining volume V/B≤Cn'. The offset λ absorbs the fixed factors. Therefore the original theorem reduces to the case in which all remaining side lengths exceed M; constants can be chosen using the original d. In this reduction n' grows with n. In particular at least one remaining step differs from 1 for n'≥2. Relabel the slice n, V and its dimension d'≤d.

Fix a reference e₀∈E and write z_e=∏ r_i^{e_i−(e₀)_i}. Put S=Σ_i L_i h(r_i)>0. We first show that

    Σ_{e∈E} h(z_e) ≥ nS/(12Cd).                                  (1)

For any chosen coordinate i, slice E into the V/L_i coordinate lines in direction i. A line containing m≥2 cells at integer positions t₁<⋯<t_m satisfies

    (m−1) Σ_{e on line} h(z_e) ≥ h(r_i) Σ_{j<l}(t_l−t_j)
                              ≥ h(r_i)(m³−m)/6

by the height triangle inequality applied to every pair. Dividing, or treating m=0,1 directly, gives the lower bound m(m−1)h(r_i)/6 for the sum on every line. By Cauchy–Schwarz, Σ_lines m²≥n²/(V/L_i)≥nL_i/C. Hence Σ_E h(z_e)≥ n(L_i/C−1)h(r_i)/6≥nL_i h(r_i)/(12C) for L_i≥2C. Taking a coordinate that maximizes L_i h(r_i) proves (1).

Write z_e=u_e/v_e in coprime positive integers and N_e=u_e+v_e. For e≠e₀ each N_e is a primitive anchored pair sum. In a common integral scaling, it divides the actual anchored sum since the two summands have reduced ratio u_e/v_e. Moreover h(z_e)≤log N_e≤S+log 2. Since h(z_{e₀})=0, (1) gives

    nS/(12Cd) ≤ Σ_{e≠e₀}log N_e = Σ_{p,j} m_{p,j} log p,              (2)

where m_{p,j} counts the e≠e₀ for which p^j|N_e. Let k be the number of primes in the restricted primitive-sum support.

For any fixed ε in (0,1), divide the rescaled exponent box (e_i/L_i)_i into at most (2/ε)^{d'} patches of coordinate diameter at most ε, using ceil(1/ε) intervals on each axis. If m_{p,j}≥1, one patch contains at least m_{p,j}(ε/2)^{d'} active points. Fix a reference cell in that patch. Every other active point supplies a distinct offset vector w satisfying

    |w_i|≤εL_i;     z(w)=∏ r_i^{w_i} ≠ 1;     p^j divides D(w),

where D(w)=|num(z(w))−den(z(w))| for the reduced fraction. Indeed p divides neither u_e nor v_e for any active point, and each z_e≡−1 modulo p^j. The quotient for two active points is a p-adic unit congruent to 1, giving the divisibility. Distinct represented values ensure z(w)≠1. Define W to be *all* integral w with these coordinate bounds and z(w)≠1, ignoring p. We obtain

    m_{p,j} ≤ (2/ε)^{d'} (1 + Σ_{w∈W} 1_{p^j|D(w)}).                 (3)

The nonempty levels for a given p have p^j≤2 exp S, so the total cost of the 1 term, before its prefactor, is at most k(S+log 2). For each w∈W the sum of log p over all p^j dividing D(w) equals log D(w)≤h(z(w))≤εS. With all L_i≥1/ε there are at most 3^{d'} ε^{d'}V choices for w. Summation of (3), keeping its own dimension d' consistently in the short-vector term, bounds (2) above by

    (2/ε)^d k(S+log 2) + 6^d ε V S.                                    (4)

Choose ε=1/(24Cd · C · 6^d) and M≥max(2C,1/ε). The second term in (4) is at most nS/(24Cd). Since some step differs from 1, S≥log 2. Thus (2)–(4) imply k≥(ε/2)^d n/(48Cd) on the selected slice. Restoring its constant loss proves the theorem.

The argument uses no bound on the heights of the generators or the represented integers. The conclusion concerns a specified structured family and does not resolve the unrestricted Erdős upper variant.
