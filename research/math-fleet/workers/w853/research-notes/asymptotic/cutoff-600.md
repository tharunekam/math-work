# Permanent minimum for every distance-band permutation from order 600

For the natural matrix D with entries |i−j|, let A have entries f(|i−j|), where f permutes 1,…,n−1 and fixes 0. Put q = Σ_d(f(d)−d)²/n². For all n ≥ 600,

    log(per(A)/per(D)) ≥ q/256.

In particular D uniquely minimizes the permanent for every such n. The order-700 result handles n ≥ 700. On the remaining orders 600 through 699, the following bounds overlap.

| Displacement q | Certificate | Numerical comparison |
|---|---|---|
| 0 through .010 | finite-gram-minors.js | integrated adverse factor ≤ 1.1216983, endpoint gain ≥ 1.1629659 |
| .010 through .015 | finite-schatten-medium.js | least adjusted lower 1.1950584, natural upper 1.194150422 |
| .015 through .200 | reverse-holder-medium.js | least adjusted lower 1.1964618, natural upper 1.195568488 |
| .169 upward | capacity-finite-ladder.js | global scale gain at .466, followed by verified thresholds .194 and .169 |

The intermediate proofs appear in finite-schatten-medium.md and reverse-holder-medium.md. The finite cutoff uses the existing 4096-site profile. For the broader middle interval the raw overlap is at least .307722587 at N=600 and z=.200, from interpolation-shape.js. The same calculation for the 550 shelf at z=.171 gives .310448048.

## Natural Gram bounds and the small-displacement proof

Use a_i = n u_i for the natural symmetric scaling. The finite residual check for orders 500 through 699 gives 1.0836 < a_i < 2.542, n max|Δa_i| < 3.923, total variation < 2.917, endpoint < 1.0843, and mean(a_i²) < 3.644. The product of four approximate scales differs from its exact value by at most a factor (1.000001)^4 in either direction. For the normalized stochastic row v_i(k)=n(S₀)_{ik}, use the normalized inner product n⁻¹Σ_k. Its Gram matrix is

    G_ij = a_i a_j n⁻³ Σ_k a_k² |i−k| |j−k|.

For i ≤ j the product inside the sum equals (k−i)(k−j) off the middle interval and its negative between i and j. Prefix sums of a_k², k a_k², and k²a_k² give each G_ij by integer arithmetic. Round both endpoints for every entry before taking any maxima or differences. The squared row norms are ≤ 1.391, the diagonal diameter is < .227873, and in each fixed Gram row the full range is < .752485. The programs in natural-profile/finite-gram-constants.js and natural-profile/finite-scale-constants.js reproduce these bounds for all 200 orders.

On the interpolation D+t(A−D), the scale multipliers lie between v₋ and v₊. In an interval ending at parameter b the normalized L² change of each stochastic row is at most

    U = √1.391 max(v₊²−1, 1−v₋²) + b v₊² (2.542)² √(2q/n).

For the natural portion of the row use its L² bound. For its perturbation each distance appears at most twice. Subtract the constant row 1 from every stochastic row. Each centered natural row has norm ≤ √.391, and the squared norm of each perturbed stochastic row is therefore at most 1+(√.391+U)². A centered inner product changes by at most 2√.391 U + U². A difference between two such inner products changes by at most 4√.391 U + 2U². This applies both to differences of diagonal Gram entries and to differences within a fixed row. All rows have mean one, so centering preserves those differences. Insert the resulting bounds into the incident-subtracted minor recurrence of cutoff-1200.md and cutoff-1000.md. The rest of the small-displacement certificate uses the one-sided autocorrelation proof at order 700. The integrated gain minus loss is greater than 1/256. The 600-order ledger stops at 699, its largest allowed order for the terminal switching bound.

## Reproduction

From this directory run `node natural-profile/finite-scale-constants.js`, `node natural-profile/finite-gram-constants.js 500 699`, `node finite-gram-minors.js natural-profile/profile.json`, `node finite-schatten-medium.js natural-profile/profile.json`, `node reverse-holder-medium.js natural-profile/profile.json`, and `node capacity-finite-ladder.js natural-profile/profile.json`. The all-order Lean theorem remains open. The separately verified finite dimensions currently extend through 20.
