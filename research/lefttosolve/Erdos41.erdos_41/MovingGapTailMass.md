# Normalized-gap mass on every moving logarithmic interval

Use the definitions and proofs in `UniformLogCubicHoles.md` and `LogarithmicGapTailMass.md`. For every infinite B₃ sequence, every fixed real threshold `K≥0`, and any positive integer endpoints `M<N` with `W=log(N/M)→∞`,
```
liminf (1/W) Σ_(M≤j<N, D_j>K) D_j/(j+1) ≥ δ/3888,
where D_j=(a_(j+1)-a_j)/(j+1)²
and δ=1/(168·246·log 64).
```
The estimate is uniform in the choice of the sequence, so it also holds for a varying sequence on each interval. If one fixed cubic bound `a_j≤D(j+1)³` holds, the same proof with the original heights gives the sharper constant `δ/486`. The thresholds `K` are held fixed as the interval widths diverge.

## A uniform finite estimate for cube-root starts

For every pair of positive integers `U<V`, the signed ticket proof gives
```
Σ_(U<k≤V, k∈E_h(A)) 1/k ≥ δ log(V/U) - O_h(1).
```
To see uniformity in the location of the interval and the B₃ set, use the construction from `UniformLogCubicHoles.md` at initial comparison rank `b=max(16^L,⌈U/(4h)⌉)`. Every consecutive complete superblock of ratio `Q=16·4^L` contributes at least `L/(168·246)`. Its first starting coordinate `4hb` is at least `U` and at most `C_h U`. Only a bounded number of superblocks, depending on `h`, is lost to rounding and the two ends. A possible start at `U` has weight at most one. The resulting additive error depends only on `h`.

## Direct argument with a cubic bound

The original heights `y_j=⌊∛a_j⌋` satisfy `(j+1)/9-1≤y_j≤D^(1/3)(j+1)`. In particular `log((y_N+1)/(y_M+1))≥W-O_D(1)`. Apply the preceding estimate on the interval of heights between `y_M` and `y_N`, moving an endpoint of zero to one if needed. Every empty start strictly beyond `y_M` and no greater than `y_N` belongs to a gap with `M≤j<N` and `r_j=y_(j+1)-y_j>h`. The charge bound is `9r_j/(j+1)`. For `r_j≥2` the normalized raw gap satisfies `D_j≥r_j/54`. Taking `h≥max(1,54K)` and dividing the estimate by `W` proves the capped constant.

## Re-centering removes the cubic bound

It suffices to treat `N>2M` and `W≥1`. Re-center the tail at rank `M` by taking `b_i=a_(M+i)-a_M`. Its triple representations are unique, because adding `3a_M` recovers the corresponding triple equality in the original sequence. Set `z_i=⌊∛b_i⌋`.

If `b_M≥8M³W`, the first `M` gaps already carry enough mass:
```
Σ_(M≤j<2M) D_j/(j+1) ≥ (a_(2M)-a_M)/(2M)³ ≥ W.
```
Removing the terms with `D_j≤K` costs at most `K Σ_(M≤j<2M) 1/(j+1)≤K`.

If `b_M<8M³W`, then `z_M≤2M W^(1/3)`. Universal triple counting for the translated sequence gives `z_(N-M)+1≥(N-M+1)/9`. Consequently
```
log((z_(N-M)+1)/(z_M+1)) ≥ W - (1/3)log W - O(1)
```
once `N/M` grows. Every empty `h`-run in these translated cube-root heights lies in a gap with `M≤i<N-M` and `r_i=z_(i+1)-z_i>h`. Use original rank `j=M+i`. Because `i≥M`, one has `j+1≤2(i+1)`. The reciprocal mass charged to the gap is at most `9r_i/(i+1)≤18r_i/(j+1)`. The raw increment is the same in both sequences, and for `r_i≥2` the difference-of-cubes bound gives
```
D_j ≥ r_i(i+1)²/(54(j+1)²) ≥ r_i/216 .
```
Choose an integer `h≥max(1,216K)`. The finite cube-root-start estimate implies
```
Σ_(M≤j<N, D_j>K) D_j/(j+1)
 ≥ (δ/3888)(W-(1/3)log W) - O_K(1).
```
The same lower estimate for all sufficiently large `W` follows from the first case too. Division by `W` proves the claim.

As in the beginning-interval result, every superlinear nonnegative function of the normalized gap then has logarithmic average tending to infinity on every such moving interval. The stronger uniformity in moving rank endpoints is proved here on paper. The widened-band empty-start tiling is kernel-checked at `0eca0976adcd9bad0d474258cc0b2a0fe3516087`. The full beginning-interval finite rank-tail transfer, valid past each fixed initial rank, is checked at `1c48a9c7bcd4f59a79b21f6109838a7f795a23a6`.
