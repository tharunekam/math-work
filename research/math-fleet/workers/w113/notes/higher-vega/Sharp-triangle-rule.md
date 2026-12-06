# Sharp bound for the three policies on the higher Vega weight triangle

Fix an index $i\ge3$ and nonnegative parameters $a,b,d$ with $a+b+d>0$. Give each core vertex mass $a$, give each exterior vertex mass $b$, and add $d$ times the regular integer capacities. The three policies use total mass $T$ and threshold $b_0$ as defined in the [weight triangle proof](Higher-Vega-weight-triangle.md).

Every half chosen by the three-way rule has normalized unordered cost strictly below **65/3364**. The supremum of its chosen costs over all indices and parameters equals 65/3364. This also bounds the minimum over all halves from above. The total-variation estimate extends strictness below 1/50 to the closed neighborhood of radius **57/42050**.

## Strict upper bound

Write $i=3+k$. For an unnormalized policy upper bound $U$, set $M=65T^2-3364U$. The accompanying exact polynomial certificate expands $288M$ over the integers. For matching and interval it evaluates both $b=0$ and $b=b_0$. For parity it substitutes $b=b_0+v$ with $v\ge0$. All five polynomials have degree at most two in $k$ and are homogeneous quadratics in the weight parameters.

The four endpoint polynomials have nonnegative coefficients and strictly positive constant coefficients of $a^2,d^2$. In the parity polynomial subtract the nonnegative term $(157808+14616k^2)(a-d)^2$. The remaining $a^2,ad,d^2$ coefficients are, respectively,

$$
108032+290208k+54936k^2,\qquad 76176k,\qquad
5576000+4202448k+469800k^2.
$$

The coefficients of $av,dv,v^2$ are nonnegative, and the $v^2$ coefficient equals 1198080. Consequently the parity margin is strictly positive whenever the original weighting is nonzero. On $0\le b\le b_0$, nonzero mass entails $a+d>0$. For either low policy the exact identity

$$
 b_0 M(b)=(b_0-b)M(0)+bM(b_0)+q b_0 b(b_0-b)
$$

holds with $q=2568$ for matching and $q=5932$ for interval. For $b_0>0$ at least one endpoint has positive weight. The case $b_0=0$ is already an endpoint. Division by $3364T^2>0$ gives the bound.

## Sharpness for this choice of policy

For every integer $i\ge5$, choose $a=0,d=1,b=b_0-1=(3i-14)/12$. The rule chooses its matching half. That half's true cost equals its stated upper polynomial. Here

$$
 T=(87i-85)/3,\qquad U=(39i-38)(30i-35)/72.
$$

The normalized cost approaches $1170/(8\cdot87^2)=65/3364$. The selected halves therefore admit no smaller uniform upper bound. Whether the optimal half can always achieve a smaller uniform bound remains open in this calculation. The neighborhood radius follows from $2(1/50-65/3364)=57/42050$.

Running `python3 -S verify_sharp_triangle_rule.py` reconstructs every coefficient as a rational polynomial, checks both interpolation identities, and obtains the limit from the exact leading coefficients. Its complete standard output is [sharp-triangle-rule.json](sharp-triangle-rule.json).
