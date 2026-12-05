# Size-dependent vertex expansion and strict comparison at gaps 33 and 38

For the signed sphere sizes g_i of the original four marked generators of SL₂(Z/n), let N be the order, D₀ the diameter and a the first median of the distance. For every n≥2,

* g_i<g_j when 0≤i<j≤a and j−i≥33,
* g_i>g_j when a≤i<j≤D₀ and j−i≥38.

Consequently each subsequence with gaps at least 38 is unimodal. Every mode lies in [a−32,a+37]. Any failure of adjacent unimodality has a contiguous witness of at most **70 original ranks**. These unconditional statements concern the unsmoothed coefficients and improve the earlier 89-step comparison. Unrestricted adjacent unimodality at every modulus remains open.

The geometric input also gives a size-dependent expansion bound for every signed subset, without any distance-ball assumption. Write x=|A|/N and y=|∂⁺A|/N for its exterior vertex boundary. Then for 0≤x≤1/2,

    y ≥ x (957/10000 − (108/1000)x).

For example the relative expansion is at least 687/10000 through one-quarter volume and 417/10000 through one-half. The median sphere has at least 417N/20000 elements. Indeed the larger of the two strict sides of the median has density p between (1−g_a/N)/2 and 1/2, and its exterior lies in the median sphere. If g_a/N<417/20000, then p>0.489 and x(0.0957−0.108x) decreases on [p,1/2], giving g_a/N≥(1/2)(0.0957−0.054), a contradiction.

## Truncated tiles with a variance bound

Use the usual marked fundamental tiles of the principal modular surface, indexed by Q=SL₂(Z/n)/{±I}; the surface and side identifications are spelled out in the earlier explicit-expansion/marked-expansion-and-strict-stride.md. Write V=π/3 for the area of a whole tile. For a measurable region of normalized area p and perimeter P in ordinary units, equation (49) of De Ponti and Mondino and the Kim–Sarnak congruence bound imply

    P / area(surface) ≥ 2h p(1−p),    h=141/800.

This keeps the complete variance term in the heat-flow inequality before minimizing the surface Cheeger ratio. At time t=2, the certified lower bound for √(π/2)(1−exp(−975/2048))/arcosh(exp 2) exceeds h. The attached rational checker reproduces the bounds.

[De Ponti and Mondino, proof of Theorem 3.2, equation (49)](https://cvgmt.sns.it/media/doc/paper/4217/Buser%40inequalityFinal.pdf) · [Sarnak, Fields Institute Lectures, equation (25)](https://web.math.princeton.edu/sarnak/SarnakFieldsNotes.pdf)

Truncate all tiles at height 20, and write U=V−1/20. Their vertical side length L₀=log(40/√3) is larger than their rotation side length S=log 3. For a projective vertex set of density u, its union of truncated tiles has area |Q|Uu and at most |Q|u/20 additional cusp-top perimeter. If W is the exposed length along the original marked sides, then

    W/|Q| ≥ a₀u−b₀u²,
    a₀=2hU−1/20 ≥ A=0.30151,
    b₀=2hU²/V ≤ B=0.33474,       L₀≤L=3.1396.

This works on either side of half volume. We also need to relate W to **exterior vertex** count. For each exterior neighbor tile with t∈{0,1,2} translation sides and s∈{0,1} rotation sides facing the set, its present charge is tL₀+sS. Add the tile if (2−t)L₀+(1−s)S is smaller. Mutual adjacency of tiles selected in this single step can only lower the final perimeter. The lower of the two charges is at most L₀ in every case. If the original exterior density is e, the rounded set consequently has density u+j for 0≤j≤e and exposed length ≤|Q|L₀e.

## Transfer the variance through the signed center

For n>2, let F and P be the projective fibers with respectively both signs occupied or at least one sign occupied by A. Put s equal to the number of singleton fibers divided by N. The projective densities of F and P are x−s and x+s since N=2|Q|. Every signed closed neighborhood contains two points over the projective closed neighborhood of F and at least one over that of P. Thus the sum of the two projective exterior densities is at most 2y. Also s≤y: on each rotation square, the number of exterior rotation neighbors is at least the number of antipodal sign pairs occupied at exactly one end. This follows by inspecting the four positions on the square.

Apply the tile rounding separately to F and P, and let j₋,j₊ be the densities added. These are nonnegative and j₋+j₊≤2y. Write J=(j₋+j₊)/2. Averaging the two bounds for W, and using their upper bounds from rounding, gives

    L y ≥ A x − B x² + (A−2Bx)J
                       − B[s² + s(j₊−j₋) + (j₋²+j₊²)/2].

The bracket is at most 5y² by s≤y and j₋+j₊≤2y. At n=2 the projective graph already is the signed graph; take the same set twice with s=0. In all cases,

    [L + max(0,2Bx−A)]y + 5By² ≥ x(A−Bx).

Put R(x)=0.0957−0.108x. For 0≤x≤1/2 and each m=0,1 the following rational cubic is positive:

    A−Bx − [L+m(2Bx−A)]R(x) − 5Bx R(x)².

The checker evaluates all four Bernstein coefficients on each of [0,1/8], [1/8,1/4], [1/4,3/8], [3/8,1/2]. They are all strictly positive. Comparing the increasing quadratic left side of the preceding inequality at y=xR(x) proves the claimed profile.

## Transfer the profile to actual ranks

Write B_i for the signed closed ball size and T_i for the number at distance at least i. Moving forwards along B before the median or backwards along T after the median increases the normalized volume from v to at least Φ(v)=v[1+R(v)]. For T we use the containment of its closed neighborhood in the next larger superlevel. The final sphere under comparison has size at least NR(1/2)v for the preceding volume v≤1/2.

Here are exact bounds for strings of t such growing steps ending at a volume ≤1/2. Start u₀=1/2 and let u_k be the least multiple of 10⁻⁹ with Φ(u_k)≥u_(k−1). The map Φ increases strictly on [0,1/2], so the volume k steps before the end is at most u_k. Its growth factor is at least 1+R(u_k). Consequently the final boundary rank is at least K_t times the starting volume (both in vertex counts), with

    K_t = R(1/2) · product_(k=1..t) [1+R(u_k)].

The exact rational checks are K₃₂·606/233>1 and K₃₄·87835/39304>1. The separate Lean file states the strict integer conclusions for the same growth chains, rounding their multipliers further down to millionths. It does not assume a limiting profile or use floating-point arithmetic.

For n≥67 the signed integral radius-11 ball injects: its 2,424 matrices have every entry of absolute value ≤33. Thus B₁₁=2424=(606/233)g₁₁. The sharp consecutive Fibonacci bound proved at e2fd9c27c0116ddcdb376c1cb6a9da0801033fc2 gives g_(k+1)≤(34/21)g_k whenever k≥6. Indeed the consecutive Fibonacci ratios after 34/21 stay below that upper bound. Since 1+(606/233)(21/34)≥606/233, induction gives B_i≥(606/233)g_i for all i≥11. For j−i≥33 before the median, the last 32 ball steps end at B_(j−1) and start at a ball containing B_i. Their final boundary exceeds g_i. At i≤10 use the initial ball B₁₁ and t=i+21 instead. The checker gives 2424K_(i+21)>g_i for each of the eleven exact initial ranks.

On the late side let j−i≥38, with both radii between the median and the diameter. The three ranks just before j, together with g_j, give

    T_(j−3) ≥ [1+21/34+(21/34)²+(21/34)³]g_j = (87835/39304)g_j.

All three target radii are large enough for the sharp consecutive ratio. The 34 backward steps ending at T_(i+1) start at T_(i+35), which includes T_(j−3). Their exterior rank is at most g_i and exceeds g_j. For n≤66 an independent signed matrix BFS at every modulus verifies diameter ≤31, so the two large-gap assertions are vacuous there. Its largest diameter is exactly 31. The BFS also checks the group order at each modulus.

On a spaced subsequence at most one comparison crosses the median. For the finite witness bound take a constant local-minimum plateau with strictly larger ranks on both adjacent sides. If it contains a, its flanks have distances at most 32 and 37 from a. If the plateau is wholly to one side, the two flanks and the plateau occupy at most 34 or 39 ranks by the same-side strict comparison. This proves the bound 70.
