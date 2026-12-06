# Uniform lower growth, a prescribed critical upper density and freely prescribed profiles

Fix h≥2 and 0<ρ≤1. Put γ=2/(h²+2), G=(h+1)(h+2)(h²+1)h^{2h−3}, c=ρG^{−1/h}, and κ=2^{−(1−1/h)}c. There is a single infinite B_h set A extending any finite nonempty B_h prefix such that

* A(X) ≫_{h,ρ} X^γ for every sufficiently large X, with lower logarithmic exponent exactly γ;
* limsup A(X)/X^{1/h} = c;
* for **every** measurable f:[0,1]→[0,κ], some increasing integer observation scales X_n have the finite measures X_n^{−1/h} Σ_{a∈A, a≤X_n} δ_{a/X_n} converging weakly to f(t)dt.

Thus a single B₃ set can simultaneously maintain X^{2/11} lower growth, have positive critical upper density, and realize every bounded profile in a nontrivial interval of densities, including zero. The coefficient here comes from the unoptimized rectangular field encoding. Other constructions on w48 address larger critical upper coefficients and unrestricted endpoint profiles separately.

## Uniform coordinate cells

Use [SubfieldMomentGrowth.md](SubfieldMomentGrowth.md). Choose p comparable to √R with R≤p². Design the low marker using the upper bound p² for R in its defining formulas, so U=(hp)², T=(h+1)(U+p²), L=(h+1)(h+2)(U+p²). Write b=hp and S=L b^{2h−3}. Then pS=Gp^{2h} exactly. Every fresh site with a=i+jη lies in the half-open cell [jS,(j+1)S), which has precisely p candidate sites. This is because j is the unique most significant digit and the combined low payload and marker are below L.

Keep all the sites in the first

    J = max(1,ceil(p^{2hγ−1}))

cells (at most p cells, once p is large). They form an initial segment of the full candidate row, of size pJ ≥ p^{2hγ}. Their size is o(p²), since 2hγ<2. They suffice for every intermediate lower bound. Before the first omitted site the unrestricted finite-block lower bounds apply; after all J cells have appeared they already supply the bound for X up to pS. The initial old row has size at least a fixed positive multiple of p^{2/h}, ensured inductively by retaining floor(ρp) sites in each of the last floor(p/2) cells in every large stage. The final occupied cell yields height comparable to pS. The Vandermonde interval estimate from [SubfieldMomentOptimality.md](SubfieldMomentOptimality.md) still supplies the matching upper count at X=floor(p^{h+2/h}), since only thinning occurred.

In each cell outside the first J retain at most floor(ρp) sites. At infinitely many full-profile stages retain exactly this number in every cell after J. Normalized at its physical top, the count then tends to ρG^{−1/h}. For the upper bound at arbitrary scales it suffices to check that the large density of the old endpoint survives only while the new contribution is negligible. For X≤S the new points all come from j=0, except possibly one cell-boundary point; their count is at most O_h(min(p,1+X/p^h)) by the affine Vandermonde bound. Dividing by X^{1/h} for X≥R gives o(1) uniformly, since the maximum of the nonconstant term occurs at X of order p^{h+1} and is O(p^{−1/h}). At X≥S but X/(pS)→0, the simple bound p(1+X/S) likewise gives o(X^{1/h}), and the old contribution is negligible. At macroscopic X/(pS)→t>0, all cells except the first J contribute at most ρp each, the first J contribute o(p²), and old sites contribute o(p²). The normalized upper bound tends to at most c t^{1−1/h}≤c up to the endpoint; across the remaining gap before a next effective contribution the denominator only grows. More explicitly, for X≤S close to the old endpoint the old normalized count is bounded by its immediately preceding endpoint ratio, whose bound follows from this macroscopic estimate. This proves the exact upper limit.

## Prescribing observed measures

Use X=floor(pS/2), which falls halfway through the stage. Retain the top-half reserve described above, and ignore the one possible half-cut cell when choosing free counts. The initial J cells and the one boundary cell have negligible total normalized mass at this observation scale. For each remaining full cell below X let I_j=[jS/X,(j+1)S/X)⊆[0,1]. Its length is S/X and its admissible capacity after normalization is floor(ρp) X^{−1/h}. The associated density floor(ρp) X^{1−1/h}/S tends to κ. Given 0≤f≤κ, request in each such cell the nearest nonnegative integer to X^{1/h} ∫_{I_j} f, clipped at floor(ρp). Rounding one per cell costs O(p)/X^{1/h}=o(1) in total, and clipping costs o(1) because the uniform limiting cell capacity density is κ. The particular retained sites in a cell do not matter: its normalized diameter tends to zero uniformly. The old contributions also vanish after normalization. Integrating bounded continuous test functions, by uniform continuity, proves convergence to f(t)dt.

Finally take a countable weakly dense collection of densities in [0,κ], for example rational-valued step functions clipped at κ with rational endpoints. Schedule each one infinitely often in between the full-profile stages. For any other target density, a diagonal subsequence of the scheduled approximations converges to it. This single set therefore realizes all the stated profiles. Its zero endpoint profile is compatible with the all-scale power lower bound, since γ<1/h.

Compare the independent w48 universal-profile construction [e9bd078a0d9f32044003bf8707c3a996bd1fbea1](https://github.com/tharunekam/math-work/commit/e9bd078a0d9f32044003bf8707c3a996bd1fbea1) and the Singer joint endpoint construction [00bd8f4c60d722b7fb0c3417515c7900bc678ef4](https://github.com/tharunekam/math-work/commit/00bd8f4c60d722b7fb0c3417515c7900bc678ef4).
