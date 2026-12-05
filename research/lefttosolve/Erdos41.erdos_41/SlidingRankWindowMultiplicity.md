# Large gaps in every sliding rank window at most dyadic scales

Assume `a_0<a_1<⋯` is B₃ and `a_i≤[d(i+1)]³` with an integer `d≥1`. Put `g_j=a_(j+1)−a_j`. For integers `J≥1`, `K,p≥0`, consider a dyadic exponent `v∈[J,2J]` favorable if **some** starting rank `b≥0` satisfies

```
#{j∈[b,b+2^v) : g_j>K·(2^v)²} ≤ p.
```

There are at most `2^22 d(K+1)(p+1)` favorable exponents. Thus every other exponent enjoys a simultaneous lower bound of more than `p` actual large gaps in **every** window of length `2^v`, including windows at rank zero and arbitrarily far out. No common choice of origin for different scales is required. The threshold uses the window length. `ManyExceptionalGaps.md` gives the stronger inverse-count sum for dyadic windows at their own ranks.

## Uniform anchor intervals and arbitrarily placed middle intervals

Write `P=p+1`. If `J≤2048dP`, the claimed bound holds from `J+1` alone. Assume `J>2048dP`. Partition `[J,2J]` into at most five consecutive pieces `s≤v≤u` of width at most `⌈J/4⌉`. On a piece use

```
m=2^v, X=2^(2u), r=2^(2(u−v)), e_v=⌊m/(2048dP)⌋.
```

Then `m²r=X`, `m≥4096dP`, `e_v≥m/(4096dP)≥1`, and `r≤m/(256P)`. For the last bound, `m/r=2^(3v−2u)≥2^(J/2−2)≥J/4≥256P` in the stated range. Also `e_(v+1)≥2e_v`. These disjoint anchor-rank intervals are the scale labels.

For each favorable exponent choose one witnessing window. Removing its at most `p` bad edges makes at most `P` smooth stretches of total length at least `m−p`. Keep stretches of length `ℓ≥m/(4P)`. The discarded stretches have total length at most `m/4`, and `p≤m/4`, so the kept stretches have total length at least `m/2`.

Fix a kept stretch beginning at rank `b`. Set `t=⌊ℓ/32⌋`; thus `t≥ℓ/64≥m/(256P)≥r`. Issue tickets for all

```
e_v≤i<2e_v,   b+t≤j<b+2t,   0≤q<r.
```

We have `2e_v≤t`, so `i<j` even when the stretch starts at zero. Also `d(i+1)≤2de_v≤m/(1024P)≤t`, giving `0<a_i≤t³`. The previously checked `SmoothStretchCrossing.window` with base rank `b+t` applies: its whole working interval ends at `b+17t≤b+ℓ`. The first `c` such that `a_c≥a_i+a_j` occurs strictly past `j`; the signed value `a_i+a_j−a_(c+q)` belongs to `[−Km²r,0]=[−KX,0]`.

Equality of any two emitted signed values forces the same ordered positive ranks `i,j` and the same negative rank, by the B₃ property. The anchor rank `i` now identifies the exponent, including when the selected windows for different exponents overlap or coincide in some ranks. Inside one witnessing window, `j` identifies its stretch. The offset is then determined by the common first crossing. All issued values across the entire piece are distinct.

The kept stretches at exponent `v` have `Σt≥m/128`, so one favorable exponent spends at least

```
e_v·r·Σt ≥ X/(524288dP)
```

distinct signed values. The available interval holds at most `KX+1≤(K+1)X`. There are at most `524288d(K+1)P` favorable exponents per piece, and five such pieces fit within the stated absolute constant.

This is a finite paper deduction. The local cubic span and smooth-stretch crossing used above passed the pinned Lean kernel at `1b4ac97697e6ac4c66d9a7d6d951693fe9faa8fb`. The recently verified fixed-origin common packing theorem uses disjoint middle intervals across all scales; this sliding-window proof uses disjoint anchor intervals across scales instead.
