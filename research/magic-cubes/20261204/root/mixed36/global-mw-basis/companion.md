# Reconciling the two rank-six computations on the same six cubes

The earlier [weighted gap 3367 calculation](../../../algebra2/rank_six_audit.md) treated the 3-isogenous companion and already established its rational rank. Its torsion generator has order three. The newer [quotient calculation](README.md) uses the torsion-free short curve and a basis labelled by six positive values of M. The following explicit isogeny identifies their coefficient systems and allows reuse of both computations.

Put k=N/216, B=−432k², c=6/35929. Divide the quotient coordinates by 36 and 216 to get a point (x,y) on y²=x³+B. On the weighted curve with coefficient 16(c³k)² its image has coordinates

    c²(x³+4B)/(9x²),    c³ y(x³−8B)/(27x³).

In the archived column order (P,L,M,A,B,C), the six images have rows

    342         0   0   1   0   0   0
    5208        0   1   0   0   0   0
    618        -1   0  -1  -1  -1   0
    11742       1   0   0  -1   1   1
    12696       1   0   1   0   1  -1
    15000      -2  -1   0   1   1   0

All torsion coefficients are zero. The determinant is −9, matching the older free-part image index. The change of coordinates distinguishes the new basis saturation on the torsion-free model from the previously established rank bound. The checker finds the displayed coefficients by two-prime matching and verifies the actual equalities by exact rational elliptic-curve addition.

From this directory run `node companion.cjs` and compare to `companion.json`.
