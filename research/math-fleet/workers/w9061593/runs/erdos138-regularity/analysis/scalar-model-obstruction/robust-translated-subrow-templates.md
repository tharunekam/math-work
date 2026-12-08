# Physical scalar models from approximate translated subrows

Fix n≥1, d>0, and finitely many true physical one-dimensional templates D_j⊂F_p with densities σ_j≥σ>0. Let S⊂F_p^n be an arbitrary marked original domain, with a scalar function g:S→F_p separately sixth-Freiman on its original coordinate rows. Let V⊂S have density at least d. Suppose every coordinate row R of a point in V contains almost all of some translate z+D_j, with the type j and offset z allowed to depend arbitrarily on the full original row. Extra sites of R are unrestricted.

For example, it suffices that the holes E=(z+D_j)∖R have absolute density η≤σ_j^(4/3)/16. The sharper hypothesis is that the normalized additive energy of E is at most 1/4096 of the normalized additive energy of D_j. Then the positive common-step power-width physical multiaffine model holds on some ordinary box, with density and exponent depending only on n,d,σ and the number of templates. The number of different actual row domains, the arbitrary shifts, arbitrary extra row sites, and the unrelated output maps on them do not enter the bound.

## Robust common four-difference domain

For a set T let R_T be its normalized fourfold correlation, \(\widehat R_T=|\widehat{1_T}|^4\), and write J_T=R_T(0). This last quantity is its normalized additive energy, which is monotone under inclusion, satisfies σ_T⁴≤J_T≤σ_T³, and is unchanged by translations. For a template of density σ_j, let Λ_j consist of frequencies with squared Fourier magnitude ≥σ_j³/16. The rank is bounded by 16/σ_j² using Parseval, and the total omitted fourth power is ≤σ_j⁴/16≤J_D/16. If Re χ(t)≥3/4 for all retained characters then
\[
R_D(t) \ge (3/4)(J_D−J_D/16)−J_D/16 > (1/2)J_D.
\]
In fact the lower bound is 41J_D/64. Translation of D changes no term of R_D.

For A=(z+D)∩R, write E=(z+D)∖A. The reverse triangle inequality for each Fourier magnitude, the identity factoring a difference of fourth powers, and Hölder with four exponents 4 give
\[
\|R_{z+D}−R_A\|_\infty
 \le 4 J_E^{1/4}\max(J_D,J_A)^{3/4}
 =4J_E^{1/4}J_D^{3/4}.
\]
Indeed the four products in the telescoping difference have one coefficient of the true hole indicator and three from A or z+D. The fourth-power norms of the latter are bounded using actual additive-energy monotonicity. If J_E≤J_D/4096 the error is ≤J_D/2. Thus every such t has R_A(t)>0, and belongs to 2A−2A⊂2R−2R. The stated simple hole-density condition implies the energy condition since J_E≤η³≤σ_j⁴/4096≤J_D/4096.

The union Λ of all template dictionaries has size bounded solely by σ and the number of templates. Every covered row, regardless of its translation, extras or holes, has the SAME fixed small Bohr set B(Λ,ρ) within its actual 2R−2R. Only this inclusion is needed to straighten g on a row; no alignment of its arbitrary output labels is assumed.

## Local model

Simultaneous Dirichlet approximation to the finitely many linear characters gives a positive integer step q≤p^(1/2) and length L≥p^c, for c>0 depending only on |Λ|, such that every multiple jq, |j|≤L, lies in that same Bohr set. One can take a finite phase color pigeonhole on 0,…,floor(sqrt(p)) with π-sized diameter chosen so that the cumulative error over L steps is below ρ. For each row R, its actual sixth-Freiman law supplies the genuine local additive extension φ_R on 2R−2R, with g(t)−g(s)=φ_R(t−s) at marked points. The entire progression of differences lq, |l|≤L, is available independently of which sites of R are filled. Induction on l therefore gives φ_R(lq)=lφ_R(q) on this complete run. Consequently all original marks of R on any q-progression of length L agree with one scalar affine formula in the physical progression index.

Choose a translate of the common-step L-grid of marked density at least d by exact averaging over its independent coordinate translates. Any retained mark is in V, so all its original S-rows are covered; restricting the actual affine formulas to V preserves them. The genuine common-anchor interpolation theorem now gives one standard multiaffine polynomial on a positive-density family of original marks in the selected physical grid. Shrinking L by a fixed constant before selection or discarding terminal coordinate strips in an ordinary q-residue partition gives the nonwrapping version as well. The final chart has the same positive step on every axis.

This strictly generalizes boundedly many exact row domains. Even a single fixed template can generate unboundedly many genuine original domains through translations, independent deletion of sparse sets, and arbitrarily many additions. The multiplicative row-dilation example explains why arbitrary dilations cannot be treated by the same fixed physical dictionary.
