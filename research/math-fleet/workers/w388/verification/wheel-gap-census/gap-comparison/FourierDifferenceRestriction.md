# A restriction estimate for differences of affordable endpoints

Let K(x) count the distinct gaps in the actual ordinary finite unit list of the primorial through x, and put H=Y(⌊x/2⌋), L=log x, L₂=log L. For every fixed ε>0,

    K(x) ≫_ε H (L₂/L)^{1+ε}.

There is a local refinement. In the notation of FullHeightGapWindows.md, fix 0≤A<6, 0<c<6−A, Q=∏_{p≤cL₂}p. For each even g modulo Q and each subinterval [d,d+V] of [1,H] with V≫H/L^A, the number of distinct realized gap lengths in that subinterval congruent to g is

    ≫_(A,c,ε) (V/Q)(L₂/L)^{1+ε}.

This improves the earlier exponent 2 in the same full-height bounds. The upper bound K(x)≤Y(x)+1 follows from the definitions. The comparison uses H at the smaller cutoff and retains a logarithmic loss. It does not close either registered asymptotic problem.

## The translated restriction inequality

Let N be large, R=⌊N^{1/20}⌋ and 1≤Q≤N with θ=φ(Q)/Q. Fix arbitrary omitted residue classes on the index line at the primes p≤R not dividing Q. Denote their surviving set in [1,N] by U. For every 2<p<∞ and every A⊆U, put f(n)=θ log(R)·1_A(n) and δ=N^{-1}Σf. With the normalized Fourier transform on ℤ/Nℤ one has

    Σ_b |f̂(b)|^p ≪_p δ^{p/2}.

Here N is the length of the auxiliary Fourier group. It can be chosen so that the index interval supporting A has length at most N/4. The omitted residues may vary arbitrarily with N.

For precision, Green–Tao Proposition 4.2 is stated for a Selberg envelope on [1,N] with bounded linear-form coefficients. A CRT translation could be much larger than N, so applying the proposition directly to a linear form with that large constant term would miss a hypothesis. Instead use Proposition 3.1 for F(m)=Qm+1, whose coefficients do satisfy the bound. Its singular series is 1/θ. Choose a CRT shift T so that the zero of Q(n+T)+1 is exactly the desired omitted class at every p≤R with p∤Q. At primes dividing Q the form never vanishes. Its envelope β_R(n+T) is nonnegative and dominates a fixed positive multiple of ν(n)=θ log(R)1_U(n) on the interval: Proposition 3.1(i) holds at every integer m. Its rational Fourier expansion on all integers has the same coefficient absolute values as the original envelope, since translation multiplies them by phases.

In the proof of Proposition 4.1, for a bounded Fourier test supported on B with |B|≥R^η, apply Parseval directly with the bounded measure ν, using ||ν||∞≤log R ≪_η R^{η²}. This proves the restricted estimate O_η(|B|^{1+η}) in their large-B case. If |B|<R^η, dominate ν by the translated β_R inside the nonnegative smoothed square. The proof of (4.4)–(4.6) uses only the absolute values of its rational Fourier coefficients; translation has no effect on the argument. The dyadic step from (4.2) to (4.1), followed by duality as in Proposition 4.2, now yields the restriction inequality for ν. On setting the input coefficient sequence equal to 1_A, its weighted squared norm is δ. This also makes clear why no pointwise upper bound for β_R at astronomical translated integers is needed. All constants are uniform in Q, T and the chosen omitted residues. See [Green and Tao, *Restriction theory of the Selberg sieve*, Propositions 3.1, 4.1, 4.2](https://www.numdam.org/article/JTNB_2006__18_1_147_0.pdf).

## Two arms and one difference class

Use the two disjoint arms of length ℓ=⌊V/8⌋ from FullHeightGapWindows.md and write J=ℓ/Q. In each permitted residue class r mod Q, an arm contains a selectable set of at least

    c J L₂/(L² θ)

points. Every chosen point avoids all old rows through z≈√J log J/4. Replacing the old rows hitting one mark in each arm costs o(x/L); the reserved primes between x/2 and x then realize exactly those two holes. Thus the positive physical difference of **every** such pair is in the finite primorial gap set. This is precisely the affordable-endpoint consequence of the positive stock and progression estimates proved in FullHeightGapWindows.md, with François Brunel's rich-set argument credited there.

Fix an even g mod Q and choose one pair of permitted classes r,r+g. Such a pair exists prime by prime. At each odd prime two exclusions cannot exhaust all residues, and at 2 the exclusions agree. Parameterize each selected arm on its own integer index line with step Q, aligning the two local index origins in [1,J+O(1)]. Let N be an integer between 4(J+3) and 5(J+3). Then R=N^{1/20} is below z for large x and log R≍L. Choose equally many points in each arm so their common normalized mass δ under the weight θ log R lies between fixed positive multiples of L₂/L. The old classes at p≤R,p∤Q each exclude a single index class because Q is invertible modulo p. They may differ between the arms; the restriction bound holds for each.

For f_i the two normalized indicator functions, take p=2+2ε with 0<ε<1. Since ||f̂_i||∞≤δ,

    Σ |f̂_i|⁴ ≤ δ^{4−p} Σ|f̂_i|^p ≪_p δ^{4−p/2}.

The squared L² norm of the normalized difference convolution f₁*ṽf₂ is at most this same bound by mixed Cauchy–Schwarz in frequency. Its L¹ norm is δ² and it is nonnegative. Cauchy–Schwarz in physical space yields

    |supp(f₁*ṽf₂)|/N ≫_p δ^{p/2} = δ^{1+ε}.

Distinct modular index differences yield distinct actual integer differences; the index intervals have diameter less than N/2 and all their differences are converted by one fixed affine map with slope Q (or −Q, according to arm order). Every resulting length is in the required window and class. This proves the local estimate. For the global one take a window of length comparable to H and sum over all even classes. Larger ε follow from any smaller choice, since L₂/L<1.

Ramaré and Ruzsa studied sumsets of dense subsets of sifted sequences, and Ramaré obtained sharp dependence on fixed relative densities in related cases. The argument here uses the Green–Tao proof at each finite scale with independently translated arm phases, a growing small-prime modulus, and relative densities tending to zero. No transfer of an asymptotic fixed-density theorem to these varying parameters is assumed. [Ramaré–Ruzsa, *Additive properties of dense subsets of sifted sequences*](https://www.numdam.org/item/JTNB_2001__13_2_559_0/)
