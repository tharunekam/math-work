# Physical modulation, the sixth defect and singular innovation bases

Consider any bounded-cubic array of integer B₃ rows of n sites; divide the positions by n³ after translation to [0,D]. Pass to a subsequence on which the empirical rank quantile converges at its continuity points to an increasing physical profile Q and the normalized complex Fourier path converges weakly. On L²([0,1],dt) denote the limiting random linear isometry by Z(f). For step f it is the corresponding linear combination of complex path increments, and the extension follows by the exact second moment. Multiplication by an independent uniform circular phase is harmless. Write μ=Q_*dt. Its restrictions are nonatomic by local three-sum packing; in particular Q has no flat rank interval. Interpret integrals below from step tests first and then by density.

## All modulations and the complete cubic tensor

For every real η the joint law of Z(f_i) is unchanged when all f_i are replaced by e(ηQ)f_i. At finite n the physical phase is exactly a shift of the uniform angle by η/n³; its replacement by e(ηQ) for any fixed bounded step test costs o(1) in L² by quantile convergence. Let H=L²([0,1]) and let P be the map on the symmetric third tensor power initially given by P(f⊙g⊙h)=Z(f)Z(g)Z(h). On finite sums of bounded simple tensors, exact B₃ triple uniqueness gives limiting Gaussian squared norm 6||F||² before discarding escape. Indeed the 3! pairings are precisely those of coefficient slots at different sites; the O(n²) repeated triples cost O(1/n) for these bounded tests. Lower semicontinuity gives ||P||≤√6, so P extends boundedly. The positive defect operator is B=6I−P*P.

Put S(t₁,t₂,t₃)=Q(t₁)+Q(t₂)+Q(t₃). The modulation symmetry shows B commutes with multiplication by e(ηS) for every real η. Let U_Q F(ξ)=∫F(t₁,t₂,t₃)e(ξS)dt₁dt₂dt₃. The positive-operator lower bound

    B ≥ U_Q* U_Q

holds. For bounded step tensors, restrict the finite squared cubic observable to the principal frequencies θ=ξ/n³ for |ξ|≤K; it converges to ∫_(−K)^K |U_QF(ξ)|²dξ by ordinary bounded convergence. A bounded continuous truncation of the squared observable loses o(1) on the same vanishing-angle set and converges in expectation to its limiting truncated norm. Add these two contributions under the full norm and send both truncations to infinity, then extend by density. This proof also applies to mixed cubic products over arbitrarily widely separated rank blocks. For three positive interval indicators, their principal profiles are simultaneously bounded below by half their rank masses on |ξ|≤1/(6D), forcing strictly positive mixed escape.

The physical triple-sum measure S_*dt³ has bounded density ρ, directly from B₃ ordinary sum capacity ≤6. On the subspace of H^⊙3 consisting of h(S) the lower form is ∫|h|²ρ² ds, whereas the squared Hilbert norm is ∫|h|²ρ ds. Disintegrating over S, the whole operator B is decomposable there because it commutes with all character multipliers generating the bounded S-measurable functions. In a fiber with the conditional probability normalization, B_s dominates ρ(s) times projection onto the constant function. In particular there is an infinite-dimensional subspace of deficit ≥λ times squared norm for any λ below the essential supremum of ρ. Thus the essential norm of B is at least 1/(3D); a compact defect is impossible, even though its norm is at most 6.

## Quantitative transverse rank tests

For m equal rank cells and a cellwise constant f, its scalar sixth deficit E(f)=6||f||₂⁶−E|Z(f)|⁶ dominates ∫|T_Qf|⁶ where T_Qf(ξ)=∫f(t)e(ξQ(t))dt. The elementary lower bound is c||f||₂⁶/(Dm⁵). On the physical image interval I_j of rank cell j the complex measure Q_*(f dt) has mass f_j/m; the disjoint intervals have total length at most D. Integration against 1_(I_j), followed by Fourier duality and ||widehat(1_I)||_(6/5)≤12^(5/6)|I|^(1/6), gives ∫|T_Qf|⁶≥ |f_j|⁶/(12⁵m⁶ |I_j|). Smooth approximation to the interval is valid because the complex measure has no atoms. Maximize over j, use max_j |f_j|⁶/|I_j| ≥ Σ|f_j|⁶/D and Jensen. The same argument applies on an interior interval, with its relative length constants.

The arbitrary disjoint-interval square-function theorem of Rubio de Francia gives the stronger c₆||f||₂⁶/(Dm³). Project T_Qf to each frequency interval I_j, reversing signs in the Fourier convention if necessary. The restricted transform has modulus ≥|f_j|/(2m) for |ξ|≤1/(6D). The square-function L⁶ norm there gives the stated lower, and the theorem bounds this norm by C₆||T_Qf||₆. Projections can be obtained by smoothing in the frequency variable and then passing to the limit as the physical measure has no boundary atoms. The source is Theorem 1.2 in [Rubio de Francia, Revista Matemática Iberoamericana 1 (1985), 1–14](https://doi.org/10.4171/RMI/7).

In particular a representation of all scalar escape using rank-density directions of integrably bounded sixth powers of bounded-variation norms fails: alternating signs on m consecutive equal cells have integral O(1/m) against each such direction. The stronger square-function bound likewise excludes a representation with finite integrated sixth Hölder-α norm for α>1/2. This constraint concerns escape of all signed rank weights, not just the unweighted endpoint.

## Singular spectrum excludes stationary independent linear innovations

There is a complementary all-scale obstruction. Suppose μ is a compact physical profile with sixth extension estimate

    ∫ |widehat(g μ)|⁶ ≤ C||g||_(L²(μ))⁶    for every g∈L²(μ).

The physical principal bound above supplies C≤6 for an unnormalized B₃ rank probability. Fix a bounded f supported on a Lebesgue-null carrying set for a singular part of μ. For any Bessel family (v_j) in L²(μ) with bound b, i.e. Σ_j|⟨x,v_j⟩|²≤b||x||², write U_t f=e(tx)f(x). Uniformly over all such families of fixed bound,

    lim_(T→∞) T⁻¹∫₀ᵀ Σ_j |⟨U_t f,v_j⟩|⁶ dt = 0.

To prove it, choose a compact Lebesgue-null physical subset carrying all but an arbitrarily small amount of |f|²μ. At mesh η/T, the number of grid cells meeting this compact set is o(T) for every fixed η>0, since their total length is bounded by the vanishing Lebesgue measure of a shrinking neighborhood of the compact null set. The functions f times the indicators of the selected compact cell pieces span a subspace E_T of dimension o(T). For all 0≤t≤T, replacing the phase inside each cell by its value at one point approximates U_t f to L² error at most 2πη||f||₂ plus the chosen tail. Let this error be at most ε by making both parameters small. All constants may depend on f but not on the family.

The Bessel inequality gives ||v_j||≤√b and Σ_j||proj_(E_T)v_j||²≤b dim E_T. Only o(T) vectors have projected norm exceeding a fixed η′>0. For each such vector the entire real-line sixth integral is bounded by C||f||∞⁶ b³, by the extension estimate applied to f conjugate(v_j). Every remaining coefficient on [0,T] has modulus at most η′||f||₂+ε√b. Its summed sixth powers over the remaining vectors are bounded pointwise by b||f||₂² times the fourth power of this last small number. First send T to infinity, then both small parameters to zero.

Consequently a stationary sixth deficit of the form E(f)=E_ω Σ_j δ_(j,ω)|⟨f,v_(j,ω)⟩|⁶, with uniformly bounded nonnegative δ and fixed Bessel bound, must vanish on this entire singular part. The argument permits a random basis and requires stationarity only of the resulting defect. It also permits signed coefficients bounded in absolute value. This class includes replacing arbitrary independent orthonormal or tight-frame circular coordinates by scalar innovations with the same covariance and fourth moment, preserving Gaussian noise in the complement. Stationary phase averaging over all basis choices cannot repair its singular part. In contrast a true bounded-cubic B₃ profile has E(f)>0 for every nonzero f: Q is one-to-one up to endpoints, its weighted pushforward is a nonzero compact measure, and its entire Fourier transform cannot vanish identically. In particular none of these innovation models can realize a singular stationary physical tangent of a hypothetical counterexample. The previous `StationaryTangents.md` establishes the relevant singularity at typical logarithmic scales.

General positive defects of nonlinear stationary processes need not have a Bessel-family representation. The principal operator lower bound itself involves a continuum of physical character directions whose second-moment frame bound fails on singular supports. The exclusion here therefore does not imply the unrestricted Erdős statement.

## Narrow versus broad mixed weights at the cubic origin

There is a stronger obstruction using the true cubic-origin abundance, without assuming singularity. Suppose the full mixed defect of a modulation-stationary model of the stated independent-innovation type has the form

    Δ(f;g,h)=E_ω Σ_j δ_j |⟨f,v_j⟩|² |⟨g,v_j⟩|² |⟨h,v_j⟩|²,

where the conditional linear systems have a fixed Bessel bound b and |δ_j|≤C₀. For a single independent circular coordinate the proper mixed sixth deficit is exactly its scalar sixth deficit times these three squared coefficients, by the degree-six moment expansion; averaging retains the formula. The remaining Gaussian field contributes no deficit. The same estimates apply whenever this absolute mixed-coefficient upper holds. Assume the consequent deficit is invariant on simultaneously modulating f,g,h.

Fix two bounded broad physical weights g,h of norm one. For every norm-one f supported on an interval I=[x₀,x₀+r], 0<r≤1, we claim |Δ(f;g,h)|≤C_(μ,b,C₀,g,h) r^(2/3). Set T=1/r. For 0≤t≤T, remove the harmless common phase e(t x₀) and expand e(t(x−x₀)) into its power series. Write f_k=((x−x₀)/r)^k f, of norm at most one. Weighted Cauchy–Schwarz gives each squared coefficient of U_t f the time-independent majorant

    L_j=e^(2π) Σ_(k≥0) [(2π)^k/k!] |⟨f_k,v_j⟩|².

It satisfies Σ L_j≤e^(4π)b. Write Q_g(t,j)=|⟨U_t g,v_j⟩|². Entire-line sixth restriction gives ∫Q_g³≤C||g||∞⁶ b³, and similarly for h. Consequently Hölder in t yields T⁻¹∫₀ᵀ Q_g Q_h≤C_(g,h,b)T^(−2/3) uniformly in j. Average the stationary mixed deficit over the same t window, use the L_j majorants, and sum. All arguments remain uniform under arbitrary randomized families.

Now take f=1_I/√μ(I) and fixed real nonnegative, nonzero g,h supported in a broad interval of the compact physical spectrum. The genuine principal lower on the mixed product is ∫|μ̂_f|² |μ̂_g|² |μ̂_h|². On |ξ|≤1/(6D), after translation into [0,D], this is bounded below in total by c_(D,g,h) μ(I), since each nonnegative mass stays aligned to within π/3. Therefore any independent-innovation stationary model which satisfies all actual principal bounds forces

    μ(I) ≤ C |I|^(2/3)

for every physical interval. For a ranked counterexample a_i≤D i³, every rank-quantile tangent has μ([0,r])≥(r/D)^(1/3) for 0<r≤D. This violates the stronger upper at small r, even for an absolutely continuous candidate μ with unbounded density near its cubic origin. The argument also applies if g,h are supported away from the narrow interval. This supplies a separate answer to the flat-band Fourier-basis model, whose random frequency shift can satisfy the principal tests on a single band of bounded density but cannot realize the cubic-origin scaling. A general nonlinear sixth defect is a positive operator on cubic tensors and need not satisfy the displayed sum over common linear innovation coordinates.

