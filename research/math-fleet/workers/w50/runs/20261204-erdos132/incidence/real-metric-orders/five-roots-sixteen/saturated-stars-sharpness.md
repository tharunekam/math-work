# The midpoint stability constant is optimal

For 0<t<1/2 use the pins P=(0,0), Q=(1,0), and the two segments joining
```
u=(t/2, √3 t/2),   m=((1+t)/2, -√3(1-t)/2)
```
and their reflections U,M across x=1/2. The full six-site squared distance table is below. Here A=t², B=(1−t)² and C=1−t+t², so 0<A<B<C<1.

|   | P | Q | u | m | U | M |
|---|---|---|---|---|---|---|
| P | 0 | 1 | A | C | C | B |
| Q | 1 | 0 | C | B | A | C |
| u | A | C | 0 | 1 | B | C |
| m | C | B | 1 | 0 | C | A |
| U | C | A | B | C | 0 | 1 |
| M | B | C | C | A | 1 | 0 |

Thus the diameter matching is induced, all three non-diameter values actually occur at the pins, k=2, and e=1. The midpoint of um differs from the midpoint of PQ by ((2t−1)/4,√3(2t−1)/4), and that of UM is its reflection. Their squared offsets sum to (1−2t)²/2, tending to 1/2 as t decreases to zero. The coefficient in the bound Σ|M_i|²≤eD²/2 for arbitrary finite Euclidean matchings cannot be decreased. The limiting six-site configuration degenerates, but each positive t supplies distinct actual sites and intervals of examples give a strict contradiction to every proposed coefficient below 1/2.

The companion integer-grid replay enumerates every compatible set of up to five additional lattice diameters at each of D=5,10,13,17 with unit pins renormalized to (0,0),(D,0). It separately checks strict left/right ordering, the score of the true versus sorted matching, the pointwise two-pin error bound summed over all sites and the sharp rank budget. All calculations use integers. The symbolic family above, rather than this auxiliary finite search, establishes optimality.