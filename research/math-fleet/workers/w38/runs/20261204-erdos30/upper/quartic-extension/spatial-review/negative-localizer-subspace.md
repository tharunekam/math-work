# A negative subspace for the lag-two localizer

For the explicit real degree-four moment functional L at source `f3391a9f72be087b6a75c84dc064dab79e331b980bb76cf98627c04d48c61486`, define the real symmetric matrix

`G_ij=L[(1−P₂)X_iX_j]`, where `P₂=∑_(0≤a<n−2)X_aX_(a+2)`.

At every parameter `t=2^(2j)`, `j≥40`, the matrix G has at least `1024√r` eigenvalues strictly below `−tp²/2`. Here `r=2²⁰t`, `n=t²r(r−1/2)`, `p=tr/n`, `M=128t√r`, and the sites are indexed from 0 to n−1. The proof establishes a uniform quadratic inequality for every vector in an explicitly specified subspace. Its prerequisite is the single-cosine calculation in `missing-difference-localizer-obstruction.md`, SHA256 `009f44a1db5b5c3fb4afb28087075613e7c3921deeb881b4f3b26d5659491625`.

## The subspace and its block energies

On each of the two parity circles of length `N=n/2=tm`, take both real sine and cosine modes at every positive frequency `k=at≤2M`. Let Z be their joint span. These frequencies lie strictly below Nyquist because `8M<N`, so they contribute

`h=dim Z=4(2M/t)=1024√r`.

All these modes belong to the spatial frame's retained site space A. Each has `θ_k=0`, because `sin(πk/t)=0` and the denominator in the triangular-block Fourier formula is nonzero. Every real vector c in Z is m-periodic on each color, with zero mean over one period there. For a unit vector, write `ω_C` for its squared norm on color C. In each translated population of that color, its squared norm is `ω_C/t` and its sum is zero. Pairing cosine and sine at each frequency shows that the diagonal of the orthogonal projection onto Z is identically `h/n`. Therefore

`∥c∥∞²≤h/n` for every unit c in Z.

The ratio `h/t=1024√K/√t≤2⁻²⁰` supplies room for the increased sitewise error.

## Genuine and pre-spatial upper bounds

Put `ℓ=∑c_i X_i`. For a fixed partition and its counts, the conditional mean is zero. Its second moment is `b_R=∑_C(ω_C/t)∑_(j of C)a(R_j)`. The fixed total within each color cancels the linear deviations from μ exactly as in the single-cosine proof. The squared count-deviation bound `5tμ/ρ` holds in each color. Since the weights sum to one, `b_R≥E₀ℓ²−p²` and `E₀ℓ²≤101p/100` still hold.

Forcing the two endpoints of one lag edge, let s be their number in a population. The loss in centered squared wave norm there is at most `(h/n)[s+s²/(m−s)]`. Across all affected populations this costs at most `3h/n` since `∑s=2`, `∑s²≤4` and `m≥6`. The conditional sampling coefficient decrease remains at most `2s/m` and each original population wave norm squared is at most `1/t`, for a total further loss of `8/n`. Retaining the original estimate `1−E₀P₂≤21/(10r)` and `1/n<p²` therefore gives

`E₀[(1−P₂)ℓ²] ≤ [21/(10r)](101/100)p+(3h+9)p²`.

For completeness, the support and margin edits can be bounded uniformly on Z. For each lag edge, there are at most three AP completions in the diagonal part of ℓ² and six AP positions from intersecting pairs in the off-diagonal part. Each edit costs at most `4p³` and site products have magnitude at most `h/n`. Summing the diagonal contributions and both off-diagonal orientations gives at most `60h p³`. The dense cubic part costs at most `72[n/(N−4)](1+4h)p³ ≤216(1+4h)p³`. Thus the full cubic error is at most `1024h p³` for `h≥4`.

For any lag edge, at most `7n` disjoint pair positions are forbidden. Each deleted fourth moment has magnitude at most `6p⁴`. The off-diagonal coefficient has magnitude at most `2h/n`, giving a total `84h n p⁴` after summing lag edges. In the dense allowed fourth repair, the entry bound is `7000p⁴/n` and `∑_(i<j)|c_i c_j|≤n/2`, for an additional `7000n p⁴`. Since `np²<2`, `p≤1/256` and `h≥4`, the combined cubic and fourth errors divided by p² are below `4096h`. Writing L_base for the functional before the spatial edit yields

`L_base[(1−P₂)ℓ²]/(tp²) ≤ 2121/1000+(4099h+9)/t < 9/4`.

This upper bound holds for every unit vector in Z, including arbitrary mixtures of both colors and all the harmonics.

## Uniform positive signal from the full polarized frame

Use the exact weights and vectors of Section 5 in the spatial completion. In site space A, let `d=dim A` and let Θ be diagonal with entries `θ_a` in the retained real basis. The frame site covariance is exactly

`∑_v λ_v vvᵀ = (16p²/n)[(tr Θ) I_A +(d−1)Θ]`.

Indeed the two signs in each unordered pair cancel its off-diagonal outer products, leaving `16p²(θ_a+θ_b)/n` on each of the two selected mode coordinates. Summing over the other coordinate and adding the single diagonal frame vector proves the identity. Thus every unit `c∈Z⊂ker Θ` satisfies `∑_v λ_v ⟨c,v⟩²=(16p²/n) tr Θ`.

Let D be the lag-two edge vector and let `C_ij=c_i c_j` for `i<j`. The norms obey `∥D∥≤√n`, `∥C∥≤1`. As in the single-cosine proof, the spatial correction annihilates the orthogonal complement of H. Its projected arguments satisfy `n/10≤q_v(P_HD)≤2n`. The exact identity for the other argument and its projection error give

`q_v(P_H C) ≥ ½⟨c,v⟩²−5/2`.

Here `∑c_i²v_i²≤1` and `|q_v(P_H C)−q_v(C)|≤2`. Multiplying the positive square and the possible loss by the appropriate lower and upper bounds respectively gives

`2∑ λ_v q_v(P_H D) q_v(P_H C) ≥ (8/5)p² tr Θ−10n S ≥ 3tp²−10nS`,

where `S=∑λ_v` and `tr Θ≥15t/8`. This step controls interference between different components of c through the covariance identity. It does not infer negativity of the subspace from separate negative diagonal entries.

The absolute spatial bilinear residual still costs at most `22n^(3/2)S`. Since `S≤4096p² Mt/n²`, the error divided by `tp²` is at most

`40960 M/n + 90112 M/√n < 1/4`.

For example, `M/√n=128/√(r−1/2)≤256/√r`, and `r≥2¹⁰⁰`. Therefore the spatial correction increases `L[P₂ℓ²]` by more than `11tp²/4`. Subtracting this increase from the pre-spatial upper bound proves `cᵀG c<−tp²/2` for every unit c in Z. Homogeneity and the min–max principle give the claimed eigenvalue count. The uniform gap also persists for a sufficiently close rational approximation of this explicit spatial correction.

`check_negative_subspace.py` verifies the polarized covariance identity by exact arithmetic in eight dimensions and the complete error budgets at `j=40,41,42,50`. `negative-subspace-receipt.json` preserves its stdout and successful exit. The periodicity, orthogonal projection and uniform error estimates establish the claim along the infinite sequence.
