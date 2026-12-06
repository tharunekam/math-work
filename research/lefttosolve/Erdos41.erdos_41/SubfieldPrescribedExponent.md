# Prescribing every lower exponent through the quadratic subfield threshold

In the globally maximal density-one-host and profinite profile theorem [SubfieldMomentHost.md](SubfieldMomentHost.md), the exact lower logarithmic growth exponent can be chosen freely in

    0 < γ ≤ γ₀ = 2/(h²+2).

For each such γ one retains A(X) ≫ X^γ at every sufficiently large X, the same exact prescribed positive critical upper density c, and the same simultaneous realization of all joint profiles dominated by κ dt⊗Haar. In particular every exponent through 2/11 is permitted for B₃ without a logarithmic loss. This assertion uses the smaller quadratic-encoding peak constants in SubfieldMomentProfiles.md.

## Choice of the next stage and its delay

Let n be the number of old vertices and R their maximum, after the optional maximality gadget. Dense terminal reserves and the bounded gadget length ensure n is comparable to R^{1/h}. Set D₀=ceil(n^{1/γ}). Delay every new site by a common integer D in [D₀,2D₀] that is a multiple of the low radix L. Equal fresh counts are still detected modulo L; once the counts agree the common delay cancels, so graft uniqueness is preserved.

For γ>1/h² choose p comparable to √R with p²≥R, exactly as in the original construction. Then D₀=o(p^{2h}) and D₀≫L. When 0<γ≤1/h² take instead p² comparable to R^α, with a fixed α satisfying

    1/(h²γ) < α < 2/(h(h+1)γ).

The interval is nonempty for h>1, and α>1 ensures p²≥R. In this case D₀=o(p^{2h}), p^{h+1}=o(D₀), and D₀≫L. A prime in the prescribed constant-factor range exists by Bertrand. Set all radices using p² as the upper bound for R, so the macroscopic constants stay unchanged. In both regimes pS₀=G p^{2h}(1+o(1)), using the spatial-cell notation of SubfieldMomentHost.md, and D=o(pS₀).

## Sampling at a delayed front

Choose D uniformly among the indicated multiples of L, independently of the host-preserving random field transformations. The estimates of the companion host proof continue to apply to all prefixes whose original physical span is at least D₀: condition on any D, use the same pairwise variance bounds, and enlarge the upper host cutoff by at most 2D₀. This changes expected-miss bounds by at most constant factors. Here are the details for the portions compressed into the delay.

Write H₀=L b^{h−2}. The first k subfield parameters have undisplaced sites below C_h(k+1)H₀. For dyadic k with kH₀≥D₀, expected misses are O_h(ε_R k), uniformly in D. Pairwise independence conditional on D gives the earlier O(1/k) tail bound. It is enough to use these tests for k at least order p^{2/h} in the first prime regime; in the second regime the whole subfield is handled by the next argument. For the first t exterior lines the analogous conditional estimates apply whenever tS₀≥D₀, including the earlier O_h(1/p) tail estimate. All dyadic tests together have vanishing failure probability.

For each remaining family it suffices to protect one maximal prefix: take k_* = min(p,floor(D₀/H₀)) on the subfield, and t_* = min(p−1,floor(D₀/S₀)) on the exterior lines. Skip empty prefixes. Each original site of either selected family is O_h(D₀). For each fixed parameter its two low component digits are independent uniform prime-field residues, also independent of the high position. Hence every one of its possible residues modulo L has probability at most p^{−2}. Conditional on its original site modulo L and high digits, the random multiple D gives O(L/D₀) probability for any specific permitted shift. More directly, to hit a specified integer the original site must have its prescribed residue modulo L and at most one shift is then possible for each original position. Thus a displaced site has individual point probability O(L/(D₀ p²))=O_h(1/D₀), lies below C_h D₀, and misses the density-one host with probability o(1). Markov guarantees at least half of each of these two protected prefixes survive, with failure probability o(1). Their entire surviving portions occur by height C_h D₀. For larger prefixes, the preceding dyadic estimates and monotonicity apply. If the cutoff between small and large prefixes falls between two dyadic integers, the protected prefix controls the first interval up to a factor two. Likewise the distinction k below order p^{2/h} costs nothing when this old mass is present. These finite simultaneous events can be combined with the usual o(p²) total macroscopic loss, since D=o(pS₀).

## All heights and profiles

For heights up to a sufficiently large constant multiple of D₀ the old n points supply the required X^γ bound. Above that multiple, replacing X by X/C_h accommodates the delay and all constant factors in the preceding front estimates. In the first prime regime the original lower-bound proof with n comparable to p^{2/h} now gives A(X) ≫ X^{γ₀} whenever one keeps all available new vertices, since every subfield/exterior prefix that proof calls for is either a protected small prefix or one of the usual dyadic prefixes to within constant factors. Only the weaker X^γ is required. In the second regime the **whole** subfield is now available by O(D₀) and supplies ≫p sites, enough up to the endpoint since X^γ≪p^{2hγ}≤p (here γ≤1/h² and h≥2).

For arbitrary profile stages, keep the surviving initial J=max(1,ceil(p^{2hγ−1})) cells as a permanent lower-growth skeleton. Before those cells have all appeared, the preceding estimates use only available initial parameter prefixes; afterwards they supply ≫pJ ≫ X^γ at every remaining height through the endpoint. When J=1 use the subfield argument. This skeleton has o(p²) sites. At X=D no new site has entered and A(D)=n, so n/D^γ stays between positive constants, proving equality in the lower logarithmic exponent.

At macroscopic scales the delay divided by pS₀ tends to zero. It is a multiple of L and therefore of all profinite test moduli in the residue construction. Retain the same numbers in each spatial/residue bin as before, with translated observation height D+floor(pS₀/2). Normalized endpoints vary by o(1), the characteristic density cap is unchanged, and uniform continuity of test functions absorbs the vanishing displacement. The new critical ratio at intermediate heights is bounded by its undisplaced upper bound, and the upper ratio of the old row cannot increase. Full-profile stages attain the same c. The density-one maximality gadget has the same bounded effect as in the companion proof.

For the complementary larger Singer peak constants at smaller lower exponents, see [PrescribedGrowthAndPeak.md](PrescribedGrowthAndPeak.md) and [ProjectiveChartHostSampling.md](ProjectiveChartHostSampling.md).
