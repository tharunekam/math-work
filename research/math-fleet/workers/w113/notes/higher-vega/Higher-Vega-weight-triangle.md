# A strict sparse half on a two-dimensional family at every higher Vega index

For every i≥3 consider the three probability weightings on the original Υᵢ⁰⁰ that are uniform on the core, uniform on its eight exterior vertices, and proportional to the positive regular blow-up capacities. On the entire closed triangle spanned by those weightings the minimum unordered half cost is strictly below 1/51. Thus every normalized weighting within total variation distance 1/1275 of the triangle has a half of cost strictly below 1/50. All statements transfer to graphs mapping to the weighted host. At i=2 the full host theorem already gives 1/50, and the pure uniform core attains it.

Use unnormalized parameters a,b,d≥0, not all zero. Put a on each core vertex, b on each exterior vertex, and add d times the regular integer vector of Uniform-regular-segments.md. Normalizing gives the stated triangle. In the original A,B,C core order put

    P=(3i−1)a+(9i−7)d,              T=P+8b+(18i−12)d,
    c=a+3d,     h=b+(3i−2)d,       l=b+(3i−3)d,      x=b+d.

P is total core mass and T total mass. The ordinary core capacity is c and the exceptional endpoints have mass a+d. The six ring capacities are h,h,l,h,h,l in order, and both pole capacities are x. Define the threshold b₀=(3i−1)a/6+(3i−2)d/12.

## Three explicit halves

If b≥b₀, select all three even ring vertices and the odd-neighbor pole y. These are independent and carry half the exterior mass. Select all of A and the first (i−1)c/2 mass from B. This is a half of the core, including when the core is zero. Every selected core vertex has one selected ring neighbor of weight h. The j-th vertex of B sees mass (j+1)c−2d in A, for j numbered from zero. The original edge cost is bounded by

    Uₚ = c²i²/8 − (i−1)cd + hP/2.

Indeed the core contribution is c²(i²−1+1_{i even})/8−(i−1)cd, by summing the consecutive marginal costs. The selected prefix stays within the ordinary part of B.

For b≤b₀ and (i−1)a≤(3i−5)d, select all of B and exterior 0,3. Complete the half from exterior 2,5 in order. The needed mass is ((i−1)a+4b+(9i−7)d)/2. It fits in 2l by the branch condition. Each filled unit sees only one selected neighbor of mass h, so the cost equals

    Uₘ = h((i−1)a+4b+(9i−7)d)/2.

For b≤b₀ and (i−1)a>(3i−5)d, take exterior 2,5,x,y, all of A, and the first r=((i−1)a+(9i−7)d)/2 mass from B. The third-case condition implies r≤ia+(3i−2)d, since (i+1)(3i−5)−(i−1)(3i−3)=4(i−2)≥0. These exterior vertices make no edge to the selected core. Their internal cost is x²+2lx. The marginal-cost sum on the core gives the upper

    U꜀ = x²+2lx+r²/2+(c/2−2d)r+c²/8.

Specifically, filling r in ordinary bins of width c gives an interpolation remainder c²θ(1−θ)/2≤c²/8 where θ is the fractional part of r/c. The smaller final bin of B only truncates the last fill. This case has c>0. Each explicit selector has at most one partially filled vertex.

## Positive polynomial margins

For i=3+k, k≥0, expand the five expressions in the table. Every coefficient is nonnegative. The listed entries are the constant-in-k coefficients of a² and d², and verify strictness whenever a+d>0. The exact full coefficient table and a rational checker are included.

| Margin, after multiplication by 288 | coefficient of a² at k=0 | coefficient of d² at k=0 |
| --- | ---: | ---: |
| T²−51Uₘ at b=0 | 18432 | 78912 |
| T²−51Uₘ at b=b₀ | 28544 | 36212 |
| T²−51U꜀ at b=0 | 1908 | 238644 |
| T²−51U꜀ at b=b₀ | 5492 | 259490 |
| T²−51Uₚ at b=b₀+v, v≥0 | 5492 | 105572 |

In the last row the constant coefficient of v² is 18432, which also covers a=d=0, b>0. For each of the first two half constructions used below b₀, the coefficient of b² in T²−51U is negative: it is −38 for the induced matching and −89 for the consecutive core interval. Hence throughout [0,b₀] the margin is at least its smaller endpoint value. This proves strictness on the whole triangle. All coefficient identities have degree at most two in k and are homogeneous quadratics in a,d,v. Exact interpolation at three k values and the unit and paired weight vectors verifies each coefficient.

Finally trimming and refilling a half changes its optimal normalized cost by at most one half of the total variation distance between its two capacity vectors. Since 1/50−1/51=1/2550, the claimed full-dimensional neighborhood follows.
