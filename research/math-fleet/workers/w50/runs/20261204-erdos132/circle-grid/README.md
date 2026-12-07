# Effective half-density estimate from two angular grids

Take the setting and definitions of circle-effective/README.md, with 1≤k≤m/2, and put u=m−2R−2c. For every integer T≥2 either

    m ≤ 2R+2c+4(k−1),

or

    m ≤ 2R+2c+(k−1)+2[(T−1)(T−2)+⌊3m/T⌋+4].

Consequently an explicitly uniform (and usually looser) version is

    m ≤ 2R+2c+4(k−1)+8(3m/2)^(2/3)+8.

In particular the elementary allocated-edge proof gives R≥m/2−o(m) whenever k=o(m). Regular polygons attain this leading coefficient. W50 already has a stronger fixed-density additive-error result and a broader polynomial-density asymptotic; the present contribution is the alternate short proof and its explicit finite bounds. The m≤4R+6k+4c−2 elementary finite bound from the preceding note can be better at smaller m.

The lower bound N(g)≥2m−h used for ratio deficits holds for *all* g∈D even when D is not a subgroup. Thus u(h−m)≤(h+k)(k−1) holds throughout. If 2h≥3m, then h+k=(h−m)+(m+k)≤4(h−m), since k≤m/2. Hence u≤4(k−1). If no genuinely off-circle noncentral outlier exists, all circular sites except at most one radius determine only rare lengths and m≤2R+2c+1. For k=1 this can exceed the first displayed alternative by 1, but the second alternative covers it.

In the other regime D is the regular h-host and h<3m/2. Take any noncentral off-circle p at radius ρ in units of the circle radius. An old chord of the host equals a spoke precisely when their angles α,β∈[0,π] satisfy

    cos β = a+b cos α,   a=(ρ²−1)/(2ρ)≠0,   b=1/ρ>0.

Distinct common distances give distinct angle pairs, strictly increasing in both coordinates. All α lie in the grid (2π/h)ℤ, while the β come from at most two translates of this grid, given by the argument of p and its negative. If the translates agree, assign each pair to only one branch. The new observer may have arbitrary argument.

Sort the pairs in each branch by increasing α. A branch with at most two pairs contributes at most two *unconditionally*. In a larger branch every gap (H,K) between consecutive pairs has both coordinates in (0,π), and both are positive integer multiples of 2π/h. The sum of the two integer coordinates over all gaps in both larger branches is ≤2h. For a fixed such vector, put α₀ and β₀ at the midpoints of the two angle intervals. Adding and subtracting the two cosine laws gives

    cos β₀ cos(K/2)=a+b cos α₀ cos(H/2),
    sin β₀ sin(K/2)=b sin α₀ sin(H/2).

Eliminate β₀ by taking a sum of squares. The result is a quadratic in z=cos α₀ with linear coefficient 2ab cos(H/2) sin²(K/2)≠0. It has at most two real roots. Since α₀∈(0,π), each root determines α₀ and then the start of the gap; the corresponding β is unique by the first cosine law. Thus a vector occurs at most twice across both disjoint branches together. This uses open_frontier’s two-occurrence cosine-gap identity, previously developed in W50's [concentric circle note](https://github.com/tharunekam/math-work/blob/8ca6993a9a006f69b544e6b4b966c69638c7241c/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/concentric-circle-spectrum-overlap.md).

There are (T−1)(T−2)/2 positive integer vectors of coordinate sum strictly below T. They account for at most (T−1)(T−2) gaps. The rest account for ≤⌊2h/T⌋ gaps by total coordinate mass. Adding at most four for small branches or first points gives the old/new intersection bound

    I ≤ (T−1)(T−2)+⌊2h/T⌋+4.

Among the m surviving vertices p sees ≥m/2 distinct distances by circle intersection. At most I are old host chords. Even lengths absent from the smaller actual base but present in the host can safely be included in this charge. Outside I, each length is canonically rare, the possible centre radius, or one of ≤F new frequent values from the within-outlier allocation. Hence m≤2R+2c+2F+2I. Using 2F≤k−1 and 2h<3m gives the second displayed alternative. Choosing T=⌊h^(1/3)⌋+2 gives (T−1)(T−2)≤h^(2/3)+h^(1/3) and 2h/T≤2h^(2/3), which implies the stated uniform relaxation.

The prior [polynomial-density result](https://github.com/tharunekam/math-work/blob/410cd1999542e3277f46e381b76d79ee7575fe26/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/cocircular-polynomial-bound.md) applies well beyond the near-full circle regime considered here.
