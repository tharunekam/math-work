# A signed prime excess below the two-fifths offset exponent

Assume that at a real 0<x<1 the ordinary totient-ratio CDF has a finite positive derivative d. Adopt the exact notation of real-successor-prime-excess.md and the signed incoming comparison of w28-net-signed-excess-after-smoothing.md. For each squarefree positive parent A with R_A=φ(A)/A>x write T=(R_A−x)⁻¹, e=A/T, z=log T, r=log A/z, Q=1+xT, c=1/4 and U_A=(r+c)/(e z²). The root total S_U(X) sums U_A over T₀<T≤X and P⁺(A)≤T. Also write S_W(X) for the total with raw weight W_A=1/(e z²) on the very same list.

For 0<a<1 write D_a(X) for the total original U_Ap of ordered prime children with T_Ap≤X, parent in the enlarged list T₀<T≤X, P⁺(A)≤Q+T, and arithmetic cutoff η_A≤δ=p−Q<T^a. Here η_A=c_x/[e log(4AT)] uses the positive constant of the earlier theorem. Let J_a(X) use every enlarged parent weighted by U_A and integrate the exact quotient k_A(p)=U_Ap/U_A against dp/log p over η_A≤p−Q<T^a. The continuous model retains the unordered and unclipped interval, as in that theorem.

For every row of the following table, as X→∞,

    D_a(X)−L J_a(X) ≥ (ε−o(1)) S_U(X).                               (1)

| a | L | ε |
|---:|---:|---:|
| 5/9 | 21/10 | 1/2500 |
| 17/32 | 2 | 1/250 |
| 1/2 | 19/10 | 1/1200 |
| 9/20 | 3/2 | 1/60 |
| 2/5 | 1 | 1/140 |

These are signed inequalities with all parent multiplicities retained. The last row forces a genuine excess above the unrestricted continuous baseline already below the offset T^(2/5). The first row retains the 2.1 multiplier below T^(5/9). Both exponents lie below the interval-PNT exponent used to estimate the large offsets. This does not decide whether such excess is possible.

## An intermediate Brun–Titchmarsh comparison

Fix b=5667/10000>17/30. For θ=log δ/z in [a,b] put u(θ)=1/(2−θ), s=1+r. Split [a,b] into B equal rational exponent bins θ_0=a<...<θ_B=b. The prior model conversion, uniform in s≥2−o(1), has density

    (c+s u) du/(s−3/4).

Its lower endpoint at δ=η_A is u=1/s+o(1), its upper endpoint at δ=T is u=1+o(1), and fixed θ gives u(θ)+o(1). The exact kernel is

    k_A(p) = (z/z')² [c+(r+log p/z)(z/z')]/[(r+c) δ],
    z'=log(pT/δ).

On the upper range T^b≤δ≤T the interval prime number theorem majorizes the discrete row by its continuous integral plus uniform o(1). Each fixed-ratio subdivision of length hδ, h>0 fixed, stays above the 17/30 exponent with a fixed positive margin. This is precisely the earlier proof of the long-row estimate with its endpoint changed from 4/7 to b. Guth and Maynard prove the interval asymptotic. [Annals of Mathematics](https://doi.org/10.4007/annals.2026.203.2.6)

In bin j, the discrete row is at most 2/θ_j times the continuous integral plus uniform o(1). Indeed for a fixed small h>0, on a subinterval [D,(1+h)D] of growing offsets the interval Brun–Titchmarsh bound counts at most (2+o_h(1))hD/log D primes. Throughout the bin log D≥θ_j z, while log p=z+O_x(1), so this is at most (2/θ_j+o_h(1)) times the unweighted continuous count. The maximum and minimum of k_A on a fixed-ratio subdivision differ by a factor 1+O(h)+o_h(1), uniformly in r, by the displayed kernel and θ in a compact subset of (0,1). A clipped last subdivision can be bounded by its preceding full-length scale, adding O_h(1/z) per bin endpoint. Sum, first take T→∞, then h↓0; the continuous integrals are uniformly bounded. Dropping ordering and the terminal restriction only enlarges the discrete upper estimate. Montgomery and Vaughan's large sieve gives the required upper inequality with constant 2. [Mathematika](https://doi.org/10.1112/S0025579300004708)

The incoming sum of U at T≤X is at most D_a(X) plus the two discrete ranges just bounded, up to bounded initial exceptions. The total enlarged parent weight is S_U(X)+o(S_U(X)) by the established root comparison. To infer (1), it consequently suffices to bound the following deterministic expression by 1−ε uniformly in s≥2, allowing a uniform o(1) when s≥2−o(1):

    [(F(1)−F(u(b))) + L(F(u(a))−F(1/s))
       + Σ_(j=0)^(B−1) (2/θ_j)(F(u(θ_(j+1)))−F(u(θ_j)))]/(s−3/4),  (2)

where F(v)=v/4+s v²/2. For starting parents below any large fixed accuracy cutoff there are only finitely many eligible labels and bounded arithmetic ranges; then let the cutoff tend to infinity.

## Uniform exact certificates

Write the numerator of (2) as A₁s+B₁−3L/(4s). The coefficients A₁,B₁ are nonnegative rational sums. The checker forms rational upper bounds A₂,B₂ by rounding each nonnegative summand upward to the nearest 10⁻¹². It uses 64 exponent bins for all five rows. Multiplying the desired inequality by s(s−3/4)>0 reduces it to

    [(1−ε)−A₂]s² − [(3/4)(1−ε)+B₂]s + 3L/4 ≥ 0.

The checker proves a positive leading coefficient and negative discriminant for the first four rows. For the last row the quadratic and its derivative are positive at 2. Its minimum on [2,∞) is thus positive. These strict certificates also absorb the possible o(1) displacement of the lower s endpoint. No finite grid in the height parameter is used. Run the attached JavaScript with Node to reproduce the integer-arithmetic receipt.

## Separate consequence for large denominator heights

For the following rows there is an unconditional two-term bound at each hypothetical positive-derivative centre,

    D_a(X)−L J_a(X) ≥ (ε−o(1)) S_U(X) − K S_W(X).                     (3)

The simple uniform choice K=13/10 is valid in all five rows.

| a | L | ε |
|---:|---:|---:|
| 13/50 | 21/10 | 1/200 |
| 1/4 | 21/10 | 1/1000 |
| 1/4 | 2 | 1/100 |
| 1/5 | 3/2 | 1/50 |
| 1/7 | 1 | 1/500 |

Indeed U_A=(s−3/4)W_A and the numerator in (2) is at most

    A₂(s−3/4) + B₂ + 3A₂/4.

The same code verifies A₂<1−ε and B₂+3A₂/4<1.3 for each row, reporting sharper rational upper bounds for the second constant. It uses 512 bins only in the row (a,L)=(1/4,21/10), and 64 in the others. Replacing enlarged W totals by the original S_W costs o(S_U), since W≤4U and the enlarged-minus-original U weight is o(S_U). This establishes (3).

The original raw law is S_W(X)∼x exp(γ)d log log X. Thus on any sequence of horizons with S_U/S_W→∞ the same relative signed inequalities as (1) hold for the second table as well. In that case a 2.1-fold signed excess is forced below a quarter-power offset, and an ordinary signed excess is forced below a one-seventh-power offset. On other sequences (3) keeps the explicit raw subtraction.

## Remaining endpoint

The intermediate comparison uses only the aggregate budget from the long-row contraction, together with the actual uniform interval upper sieve. It makes no estimate for polynomially subunit final offsets, and leaves dispersed positive offsets below the listed cutoffs. The local short-prime upper problem and the finite-positive-derivative root remain open. The thin dyadic subcollections in pointwise-successor-offset-corridors.md may still be removed from each lower interval since their discrete weight is o(S_U) and their continuous model is nonnegative.
