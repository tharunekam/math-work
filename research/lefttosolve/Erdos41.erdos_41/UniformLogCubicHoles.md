# An absolute logarithmic density of long runs between consecutive cubes

Let `E_h(A)={k≥1:A∩[k³,(k+h)³)=∅}`. For every B₃ set `A⊆ℕ` and every positive integer `h`,
```
liminf_(T→∞) (1/log T) Σ_(1≤k≤T, k∈E_h(A)) 1/k
  ≥ 1/(168·246·log 64).
```
The same constant works for every requested run length and every set. In particular, the upper ordinary asymptotic density of these starts has the same absolute lower bound. The earlier finite scale lower bound `c_h/C_h` is an ordinary lower density estimate that depends on `h`.

## Separated cubic bands and absolute multiplicity

Use stride `B=4h`, band width `2h`, and representatives `a_i∈[(Bi)³,(Bi+2h)³)` as in `CubicHoleDensity.md`. Mark `i` bad exactly when this band misses `A`. The representatives are strictly increasing, have quadratic gap bound `a_(i+1)-a_i≤G(i+1)²` for `G=3(6h)³=648h³`, and satisfy `2a_(3m)≤a_(6m)` for `m≥1`.

As before, a box contains the `m²r` signed tickets `(i,j,c+s)`, with `i∈[m,2m)`, `j∈[2m,3m)`, `s<r≤m` and `c` the first index at which `a_c≥a_i+a_j`. Here `j<c≤6m`. All signed values `a_i+a_j-a_(c+s)` lie in `[-49Gm²r,0]`, and the values on tickets with three good coordinates are distinct across separated boxes.

Fix the third index, the offset and the first index. The crossing index `c` is then fixed, and all possible middle values lie in an interval of length at most `a_c-a_(c-1)≤36Gm²=23328h³m²`. Successive possible middle indices now have a *scale-matched* spacing. With `u=4hj+2h`,
```
a_(j+1)-a_j ≥ (u+2h)³-u³ ≥ 6h u² ≥ 96h³m².
```
Consequently this interval contains at most `23328/96+1=244` possible middle values. A bad index spoils at most `Kmr` tickets for the absolute constant `K=246`, allowing its three possible roles.

## Counting deletion mass on logarithmic scales

Put `L=4·49G+4`. For every integer `b≥16^L`, use `m_v=b4^v`, `r_v=16^(L-v)`, for `v=0,…,L-1`. Each box has size `X=b²16^L`. The number of retained tickets in all boxes is at most `2·49GX+1≤LX/2`, so at least `LX/2` tickets touch a bad index. Writing `D_v` for the count of bad indices in `[m_v,7m_v]`, the incidence bound gives
```
Σ_v D_v/m_v ≥ L/(2K).
```
The intervals `[m_v,7m_v]` overlap at most twice, since their starts grow by four and `16>7`. Inside such an interval, `1/m_v≤7/i`. Therefore
```
Σ_(b≤i≤7b4^L, i bad) 1/i ≥ L/(28K).
```

Every bad `i` contributes the `h+1` distinct starts `4hi,4hi+1,…,4hi+h` to `E_h(A)`. These sets for different indices are disjoint. For `i≥1` the reciprocal sum of this contribution is at least `1/(6i)`. Thus one block contributes at least `L/(168K)` to the harmonic sum of empty starts.

Take `b_0=16^L`, `Q=16·4^L` and repeat at `b_n=b_0 Q^n`. Each contribution lies in `[4h b_n,4h b_(n+1))`, so the contributing sets are disjoint. For fixed `h`, the number of complete blocks up to `T` equals `log T/log Q+O_h(1)`. Dividing by `log T` yields `L/(168K log Q)≥1/(168K log64)`. Partial summation bounds lower logarithmic density by upper ordinary density and gives the stated corollary.

This is a paper proof. The earlier simpler incidence encoding with width-dependent constant is already kernel checked at commit `aaee5e4c7a07817ce93b183a361140ab2b3fd24d`. A formal proof of the absolute logarithmic density estimate requires the widened gap between the comparison bands together with the harmonic summation in this note.
