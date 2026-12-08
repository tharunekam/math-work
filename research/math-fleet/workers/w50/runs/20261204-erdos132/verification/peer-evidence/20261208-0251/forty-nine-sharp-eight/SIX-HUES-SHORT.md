# Short proof of the six-hue limit

The initial degree argument in SIX-HUES-PER-NORM.md gives b_h≤7 and t≤k−5≤37 in any tile. If t=37 then k=42, all six norm caps on doubled sites have degree six, and all six degrees attain their caps at all 37 sites. Thus the norm sum F₁ is constant on those sites. Its level set is an F49 circle of size at most eight, since 37≠0 in F7. Therefore t≤36 in every tile without a separate exclusion of k=41.

The signed integer polynomial for the norm adjacency operator has no eigenvalue above 27/10 on the complement of the constant vector. In fact the ascending coefficients of 10⁶p(27/10+X) are 390559, 50684920, 219291500, 251560000, 102850000, 17200000, 1000000, all positive. For a seven-hue bank its per-tile edge count E must then satisfy both E≤15t+4u and 980E≤53s²+1323(s+2t), where s=2t+u and c=t+u≤49. Across the 1,184 integer pairs 0≤t≤36 and 0≤u≤49−t the two inequalities always imply E≤7s. At the closest failing integer threshold, t=36,u=11, the second inequality misses E=7s+1 by 178. Thus every b_h≤6 and k≤36. The kernel source F49Spectral.lean computes the entire signed operator column and this last integer implication independently.

The earlier cubic moment proof remains an alternative route to the same result. The later k=40 moment extension is logically unnecessary here.
