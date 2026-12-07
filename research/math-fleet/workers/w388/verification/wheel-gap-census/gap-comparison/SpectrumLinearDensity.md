# A linear dependence on the relative density of affordable endpoints

The full-height gap comparison improves to

    K(x) ≫ Y(⌊x/2⌋) loglog x / log x.

In the windows and even residue classes of FullHeightGapWindows.md the lower bound is ≫(V/Q₀) loglog x/log x. In detail, set L=log x, L₂=log L, H=Y(⌊x/2⌋), 0≤A<6, 0<c<6−A, v₀=c L₂ and Q₀=∏_{p≤v₀}p. The interval [d,d+V] must be contained in [1,H] and V≫H/L^A. For all sufficiently large x this holds uniformly in its location and in its specified even residue class modulo Q₀. This is a paper deduction. Its positive-stock input and the permitting of all selected endpoint pairs are those previously documented at the actual extremal height H. The logarithmic factor and the different prime cutoffs in the comparison remain material.

## An upper sieve on a chosen set of frequencies

Write N for an interval length and B for a preliminary prime cutoff with 4≤B≤N^{1/8}. Suppose U⊆[1,N] omits one arbitrary class at each prime B<p≤N^{1/4}. Put θ=∏_{p≤B}(1−1/p), ℒ=log N. For A⊆U set f=θℒ·1_A and a=Ef with E the normalized average on ℤ/Nℤ. For every finite set F of m≥1 frequencies, the normalized transforms satisfy

    Σ_{ξ∈F}|f̂(ξ)|² ≪ a [1+θ log(2m)].                             (1)

Here and below absolute implicit constants suffice. We use the proof of Olivier Ramaré's small-spectrum large sieve for primes. For arbitrary weights h on the frequencies use a sieve beginning at z₀=max(B,(2m)²), ending at z=N^{1/4}. If z₀>z, ordinary Parseval on all N points bounds the dual unnormalized square by N||h||²₂; in this case θ log(2m)≫θ log N. Otherwise the members of U are sifted throughout z₀<p≤z. A CRT translate T matches every omitted prime class in this band. Ramaré's nonnegative prime-band envelope from §4, evaluated at n+T, majorizes their indicator. Its Fourier expansion gains only unit complex phases. No bound depending on the size of T is introduced.

Apply Ramaré §5, equations (12)–(13), on the original length N interval with the original frequency spacing 1/N. Its q=1 term is O(N||h||²₂ log(2z₀)/log z). At each larger denominator its coefficient is estimated in absolute value. The off-diagonal contribution costs the same bound because ||h||₁²/√z₀ ≤ ||h||₂². The term for ordinary small primes in his application is absent: all points of U satisfy the prime-band exclusions. This proves the dual estimate

    E[θℒ 1_U |Σ_{ξ∈F}h_ξ e(ξn/N)|²]
        ≪ [1+θ log(2m)] ||h||²₂,

since θ log(2B) is bounded by Mertens. Duality, or Cauchy–Schwarz against 1_A followed by the choice h_ξ=f̂(ξ), gives (1). An ordinary dimension-one upper sieve (or the dual inequality at a single frequency) gives a≪1. This argument uses only the Fourier coefficient bounds of the published envelope and simple translation, so it also works for distinct prescribed phases for distinct U. [Ramaré, *Notes on restriction theory in the primes*, §§4–5,10](https://ramare-olivier.github.io/Maths/RestrictionTheory-IJM-06.pdf)

For a second fiber with function f' and mass b>0, let m(t)=#{ξ:|f̂'(ξ)|≥t}. For 0<t≤b, (1) gives t²m(t)≪b(1+θ log(2m(t))). In particular log(2m(t))≪log(2+b/t²) whenever m(t)>0, using θ≤1 and the elementary inversion of m/log(2m). Applying (1) to f on these frequency sets and integrating with weight 2t gives

    Σ |f̂|² |f̂'|² ≪ a b² [1+θ log(2+1/b)].                        (2)

Indeed ∫₀ᵇ t log(2+b/t²) dt ≪ b² log(2+1/b). The difference convolution has nonnegative entries and mean ab. Cauchy–Schwarz and (2) therefore give

    |A−A' mod N|/N ≫ a/[1+θ log(2+1/b)].                           (3)

The asymmetric dependence permits one family of fibers to be thin without paying for its mass twice.

## Split the arm a second time

Fix the required even class h mod Q₀, and choose one pair of compatible classes r,r+h through Q₀ in the two arms. Write θ₀=φ(Q₀)/Q₀ and J=⌊V/8⌋/Q₀. By FullHeightGapWindows.md both index intervals have length J+O(1), each contains a selected set of ≫J L₂/(θ₀ L²) affordable endpoints, and all such cross-arm differences are actual gap lengths in the specified class and interval. These sets avoid one class at each index-line prime p∤Q₀ through z≈√J log J/4. Thin them to equal sizes comparable to this lower bound.

Take B=(log J)^{1/2}, M=∏_{v₀<p≤B}p. We have M=J^{o(1)}. Partition the index sets by their residues modulo M. In either arm the permitted classes form a translate of (ℤ/Mℤ)ˣ, by the CRT. Each subinterval on its new index line has length J/M+O(1). Choose one common Fourier modulus N between 4(J/M+3) and 5(J/M+3); each fine index set fits inside [1,N/4] by translating its origin. For B<p≤N^{1/4}, every old exclusion gives one index class because p∤Q₀M and p≤z. Formula (3) applies to each pair of fine fibers. The integer difference of the two fine indices determines a unique physical difference, up to the fixed offsets and the factor Q₀M. If two index sets have the same fine residue difference their physical differences all belong to the same class modulo Q₀M.

Put θ=φ(Q₀M)/(Q₀M)≍1/L₂. Let a_r and b_s denote the normalized fine-fiber masses θ log N times the fiber counts divided by N. They are at most a constant by (1). Their separate averages over the φ(M) allowed classes are each ≫δ=L₂/L, since

    θ = θ₀ φ(M)/M,   log N ≍ L,   N ≍ J/M.

The set V' of fine classes with b_s≥c₁δ has relative density ≫δ for a sufficiently small positive c₁. For every such class θ log(2+1/b_s)≪1. Consequently each fine pair (r,s) with s∈V' gives ≫N a_r distinct differences. For h' mod M, use one pair attaining the maximum of a_r subject to r−s=h', s∈V'. The zero maximum needs no pair. The actual orientation may reverse this subtraction, which permutes the residue classes and preserves the total. The two arms may have different CRT translates of the units; subtract these fixed offsets before applying the group statement below.

## All extra prime factors are large

For t>0 put U_t={r:a_r≥t}. Matomäki's finite Theorem 3.3 bounds the sumset of two unit subsets in a squarefree modulus with ordered prime factors p₁,…,p_k. A sufficient hypothesis used here is that the second set has relative density at least ∏_{i≤l}2/(p_i−1). Its sum with U_t then occupies at least

    M · |U_t|/φ(M) · ∏_{i≤l}(1−1/p_i)

classes. Reflection converts a sum into the required difference. Take l=⌈3L₂/log L₂⌉. There are more than l primes dividing M, by the PNT. They all exceed cL₂, so ∏_{i≤l}2/(p_i−1)≤exp(−(3−o(1))L₂)≪δ, while ∑_{i≤l}1/p_i=O_c(1/log L₂) and hence the final product tends to 1. Uniformly in t, therefore |U_t−V'|≫M|U_t|/φ(M). All of these claims are finite even though the densities tend to zero. [Matomäki, *Sums of positive density subsets of the primes*, Theorem 3.3](https://users.utu.fi/ksmato/papers/SumsetsOfPrimes.pdf)

Integrating the cardinality inequality over t gives

    Σ_{h' mod M} max_{r−s=h', s∈V'} a_r
      = ∫ |U_t−V'| dt
      ≫ (M/φ(M))Σ_r a_r
      ≫ Mδ.

The fine difference classes are disjoint. Multiplying by N gives ≫Jδ actual gap lengths for the specified even class mod Q₀. Summing the global-scale version over Q₀/2 even classes gives the claimed lower bound for K(x). This use of the large minimum prime factor in M removes the generic loglog loss from the cyclic unit-set theorem. The interpolation proof in FourierDifferenceRestriction.md supplies a separate, weaker comparison using Green–Tao.

The numerical companion replays the finite weighted class step on moduli 15,35,77,105,143,385 and 1001. It evaluates the maximum in every class independently from all nine integer layers, then tests the precise rational prime-product lower bound. This is a finite check of the class calculation, not a Lean verification of the analytic inputs.

## A vanishing reserve and a comparison at the same cutoff

For the global K bound one may replace ⌊x/2⌋ by u=⌊x(1−L^{−5/2})⌋ for every sufficiently large x. Use A=0 and c=1/2 above, with a window of length comparable to H=Y(u). The PNT with its classical fixed-log-power error gives ≍x/L^{7/2} prime labels in (u,x]. In FullHeightGapWindows.md the mean mark charge from p≤H^{3/4} is O(H/(z L² L₂)) with z≈√(H/Q₀)L/4; H≪x²/L² and Q₀=L^{1/2+o(1)} show that this is at most x L^{−15/4+o(1)}/L₂=o(x/L^{7/2}). The higher-prime contribution is O(H^{1/4}L^{O(1)}+L^{O(1)}), also o(x/L^{7/2}). The per-repair exclusion of new primes dividing a difference with either endpoint is bounded by a constant. Thus all selected cross-arm pairs are still affordable. All subsequent Fourier and finite group bounds are unchanged. In particular

    K(x) ≫ Y(⌊x(1−L^{−5/2})⌋) L₂/L.

For any fixed 0<η<3/2, there is a set of x of finite logarithmic measure outside which Y(u)≥(1−O(L^{−η}))Y(x). To see this set F(t)=log(1+Y(⌊exp t⌋)); it is nondecreasing and O(t). The log increment in question is at most F(t)−F(t−2t^{−5/2}) for large t. By Tonelli on its positive Stieltjes measure,

    ∫_T^∞ t^η [F(t)−F(t−2t^{−5/2})]dt ≪ ∫_{T−1}^∞ s^{η−5/2} dF(s) < ∞.

Indeed each increment at s enters a t-interval of length O(s^{−5/2}), and partial summation applies since F(s)=O(s) and η<3/2. Markov gives the finite-measure exceptional set in t, equivalently finite logarithmic measure in x. This proves K(x)≫Y(x)L₂/L at the same cutoff outside that exceptional set, with no regular-variation hypothesis on Y.

## How far one must inspect the wheel to find these lengths

Fix 0<α<1 and instead put u=⌊αx⌋, H=Y(u). The original proof with constant slack applies. For each of the ≫H L₂/L certified distinct lengths choose its two marked sites and one repaired cover. All old prime rows through u and o(x/L) assigned repair labels suffice to cover the entire interval except the two marks. Let Q* be the product of these fixed prime labels. Then log Q*≤(α+o(1))x uniformly over the chosen pairs. CRT gives one base a mod Q*. In starts a+jQ*, the interior of the desired gap is already covered. At a remaining prime p>u at most two j classes can hit an endpoint. In any J₀ consecutive j, the union of forbidden indices has size at most 2J₀ Σ_{u<p≤x}1/p+2π(x). The coefficient of J₀ is o(1); J₀=4π(x)+4 suffices for large x. Thus every block of exp((α+o(1))x) starting positions contains an occurrence of **each** of the certified lengths. The same assertion holds for the local length windows and residue classes at fixed α. Unlike a global count of lengths in the full period P(x)=exp((1+o(1))x), this is uniform in the physical observation block. To include the second endpoint in that block too, lengthen it by H=O(x²).
