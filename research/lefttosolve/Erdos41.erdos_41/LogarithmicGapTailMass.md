# Logarithmic tail mass of normalized gaps

For any increasing infinite B₃ sequence `a_0<a_1<⋯` of nonnegative integers, put
```
D_j = (a_(j+1)-a_j)/(j+1)².
```
There exists an absolute constant `c>0` such that, for every real `K≥0`,
```
liminf_(N→∞) (1/log N) Σ_(0≤j<N, D_j>K) D_j/(j+1) ≥ c .
```
The constant is uniform in the sequence and in the threshold. Consequently, if `Φ:[0,∞)→[0,∞)` satisfies `Φ(x)/x→∞`, then
```
(1/log N) Σ_(0≤j<N) Φ(D_j)/(j+1) → ∞ .
```
This includes `Φ(x)=x log(1+x)` and every `Φ(x)=x^p` for `p>1`. No upper growth hypothesis on the B₃ sequence enters. These statements strengthen the existence of arbitrarily large normalized gaps by controlling the total contribution from gaps beyond every fixed threshold.

## Transferring empty cubic runs to gaps

Let `y_j=⌊∛a_j⌋`, `r_j=y_(j+1)-y_j`. The heights can repeat and are unbounded. If `m=⌊j/3⌋`, choosing one term from each of three disjoint rank intervals of length `m` yields `m³≤3a_(3m)+1≤3a_j+1≤8(y_j+1)³`. Thus `m≤2(y_j+1)`, `j≤6y_j+8`, and in particular
```
j+1 ≤ 9(y_j+1).
```

Let `A` be the value set of the sequence. If `y_0<k≤y_N` starts `h` empty cubic cells, no height lies in `[k,k+h-1]`. Take the last `j` with `y_j<k`. It satisfies `j<N`, `y_j<k≤y_(j+1)-h`, and `r_j>h`. All starts charged to this gap have combined reciprocal sum at most `r_j/(y_j+1)≤9r_j/(j+1)`. The starts `k≤y_0` contribute a fixed finite quantity. By the lower logarithmic density estimate proved in `UniformLogCubicHoles.md`, the harmonic mass of starts through `y_N` has liminf at least `δ log y_N` in the normalized sense, for
```
δ = 1/(168·246·log 64).
```
As `y_N≥(N+1)/9-1`, this yields
```
liminf_(N→∞) (1/log N) Σ_(0≤j<N, r_j>h) r_j/(j+1) ≥ δ/9
```
for every positive integer `h`.

For `r_j≥2`, the cube bounds give
```
a_(j+1)-a_j ≥ (y_j+r_j)³-(y_j+1)³
            ≥ 3(r_j-1)(y_j+1)²
            ≥ r_j (j+1)²/54 .
```
Choose any integer `h≥max(1,54K)`. Every tail term on the preceding display for `r_j>h` satisfies `D_j>K` and `D_j≥r_j/54`. This proves the normalized-tail claim with `c=δ/486`. For a superlinear `Φ` and any `R>0`, choose `K` so that `Φ(x)≥Rx` for `x>K`. Its lower logarithmic average is at least `Rc`. Letting `R` grow proves divergence.

## The cubic-growth case

If `a_j≤D(j+1)³`, summation by parts gives
```
Σ_(j<N) D_j/(j+1)
 = a_N/N³ - a_0 + Σ_(1≤j<N) a_j (j^(-3)-(j+1)^(-3))
 = O_D(1+log N).
```
Here `a_j≤8Dj³` for `j≥1` and `j^(-3)-(j+1)^(-3)≤3j^(-4)`. Hence under a cubic cap the ordinary first logarithmic moments stay bounded, while the tail contribution beyond arbitrarily high thresholds stays bounded away from zero. In probability terminology, these normalized gaps fail uniform integrability under the harmonic averaging of ranks.

This is a paper result derived from the widened-band logarithmic estimate. It is separate from the pinned Lean proof of individual gap spikes at `ecb093ffa60a3b105c205533c50304d970f206d1` and the proof of the fixed-width incidence bounds at `aaee5e4c7a07817ce93b183a361140ab2b3fd24d`.
