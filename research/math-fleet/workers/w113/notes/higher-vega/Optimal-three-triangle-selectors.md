# The optimal uniform bound for the three higher Vega half selectors

For each integer $i\ge3$, take any normalized point of the triangle spanned by the uniform core weighting, the uniform exterior weighting, and the regular blow-up weighting on the original higher Vega graph. Among the three explicit ordered half selectors, one has unordered edge cost strictly below

$$
 L=\frac{3-\sqrt5}{40}=0.01909830056\ldots .
$$

The supremum of the minimum cost over the feasible selectors in this three-element family is exactly $L$. The graph minimum over all halves inherits the strict upper bound. Every normalized weighting within total variation distance $(5\sqrt5-11)/100$ of the triangle therefore has a half of cost strictly below $1/50$. The three constructions and the half-cost total-variation inequality are given in the [weight triangle proof](Higher-Vega-weight-triangle.md).

## Choosing the selector

Write $a,b,d\ge0$ for the unnormalized core-uniform, exterior-uniform, and regular parameters, with $a+b+d>0$. Keep the same parity half, matching half, consecutive-interval half, their original vertex orders, and their respective unnormalized cost bounds $U_p,U_m,U_c$. Use the cutoff

$$
 s=\frac{(9i-5)a}{16}+\frac{(\sqrt5-2)(3i-2)d}{4}.
$$

When $b\ge s$, choose parity. Below $s$, choose matching if $(i-1)a\le(3i-5)d$ and interval otherwise. The parity construction takes half the exterior mass and half the core mass for every $b$. The matching capacity test reduces to $(i-1)a\le(3i-5)d$ after cancelling the $b$ terms. The mass required from the second core block in the interval construction is $((i-1)a+(9i-7)d)/2$, independent of $b$. These facts permit changing the cutoff without changing the physical halves.

## Exact upper certificate

Set $Q=L^{-1}=30+10\sqrt5$, $M=T^2-QU$, and $i=3+k$. The attached coefficient table gives $2048M$ over $\mathbb Q(\sqrt5)$ at $b=0,s$ for matching and interval, and at $b=s+v$ for parity. Each polynomial is the sum of three coefficients of $1,k,k^2$. The binary part of each coefficient has the form $Aa^2+Bad+Dd^2$. All $A,D$ are nonnegative, and at $k^0$ both are strictly positive. Every $B$ is nonnegative except the $k^0$ parity cross coefficient. In that case
$$
 4AD-B^2=34068234240-492830720\sqrt5>0.
$$
The identity $4A(Aa^2+Bad+Dd^2)=(2Aa+Bd)^2+(4AD-B^2)d^2$ proves positive definiteness there. The remaining parity coefficients of $av,dv,v^2$ are nonnegative and the constant-in-$k$ coefficient of $v^2$ is positive.

For either lower policy the endpoint margins control the entire interval through
$$
 sM(b)=(s-b)M(0)+bM(s)+qsb(s-b).
$$
Here $q=-4+20\sqrt5$ for matching and $q=26+30\sqrt5$ for interval. Both are positive. On the lower branches, nonzero total mass implies $a+d>0$. This makes each endpoint strictly positive, and hence its interpolation strictly positive. At $a=d=0,b>0$, the parity $v^2$ term gives strictness. Consequently the chosen half has cost below $L T^2$ for every finite index. Combining the half-cost total-variation inequality with $2(1/50-L)=(5\sqrt5-11)/100$ gives the stated neighborhood.

## Why three selectors cannot improve the bound

Take $a=0,d=1$, and $b=(\sqrt5-2)(3i-2)/4$ for every integer $i\ge3$. The matching and parity halves are both feasible. The interval selector needs $(9i-7)/2$ from the second core block, exceeding its capacity $3i-2$ by $3(i-1)/2$. In the two feasible upper costs the coefficient of $i^2$ equals $(63+27\sqrt5)/8$. In $T^2$ it equals $405+180\sqrt5$. Their ratio is $L$. The matching cost is exactly $U_m$, and the actual parity cost is $U_p$ for even $i$ or $U_p-9/8$ for odd $i$. Thus both normalized physical costs tend to $L$ along this sequence. Every rule restricted to these three ordered selectors has worst-case supremum at least $L$.

The verification command `python3 -S verify_triangle_optimal.py` expands the polynomials, compares quadratic-field elements by exact rational arithmetic, checks both interpolation identities and the limiting coefficients, and validates 156 original-graph halves including irrational boundary points. The same packet also includes a rational alternative with bound $3/157$, cutoff $[3(3i-1)a+(3i-2)d]/17$, TV radius $7/3925$, and 750 literal graph checks. [Optimal certificate](triangle-optimal.json) · [Rational certificate](triangle-157.json)
