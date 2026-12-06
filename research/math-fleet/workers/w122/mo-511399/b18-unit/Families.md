# Two Pell-unit constructions for B=18

Put $c=518400b^3+38880b^2+969b+8$. For every positive integral $b$, the triple $(8,b,c)$ has the fixed inputs 36 and 45 and regular input $m=64800b^2+4860b+121$. The coefficient choice $b=8$ is discarded because two coefficients coincide.

The two-factor polynomial $(bx+1)(cx+1)$ has a degree-six function-field Pell unit. In ascending powers of $b$ the two integer coefficient arrays $U,V$ are recorded in representatives.json. Exact multiplication gives $U^2-4bcV^2=64$. Hence $\alpha=(U+V\sqrt{4bc})/8$ has norm one. Multiplying $2bcx+b+c+Y\sqrt{4bc}$ by $\alpha^{2j}$ preserves polynomial abscissas. The signed pole orders at the infinities sum to six and change by $12j,-12j$. Thus every pair-square polynomial abscissa reduces to degree at most five. The fixed norm roots are $-1/40,-1/45,-1/36$. Exact infinity, local double-root, and norm checks as in the B6 proof give zero plus nine nonzero representatives from 162 linear systems. Their degrees are 0,0,1,2,3,3,4,5,5.

## The two extra inputs

The linear input $x_1=3600b+120$ has two-factor square root $31+4200b+183600b^2+2592000b^3$. Its first factor is square precisely when $u^2=28800b+961$. Thus $b=(u^2-961)/28800$, where the 16 allowed residue classes of $u$ modulo 28800 are listed in progressions.json. The first valid distinct-coefficient specialization is $b=1436$.

The quadratic input $x_2=518400b^2+23040b+276$ has two-factor square root $47+11292b+907200b^2+30585600b^3+373248000b^4$. Its first factor is square exactly when
$$v^2-2w^2=161,\qquad w=1440b+32.$$
Balancing a positive norm-161 solution by powers of $3+2\sqrt2$ puts $|w|\le\sqrt{161(3-1)/4}<9$. The integral seeds are $(13,\pm2),(17,\pm8)$. Each orbit has residue period 48 modulo 1440. The negative seeds never give $w=32$ modulo 1440. The two positive seeds have exponents 1 and 4 respectively modulo 48. The smallest two starting points are $(47,32)$ for $b=0$ and $(16337,11552)$ for $b=8$. Multiplication by $(3+2\sqrt2)^{48}$ gives all later positive parameters. The first distinct-coefficient positive $b$ is 126341910121084791117461465062952339. Both new inputs give distinct positive fourth marks together with 36,45,$m$.

The earlier input 40 is present when $108(40b+1)^2-107z^2=1$. Put $\gamma=215+12\sqrt{321}$. The norm-three orbit is $(18+\sqrt{321})\gamma^n$ with $18(40b+1)$ as rational part. Its first positive parameter is $b=1983031$.

## Finite affirmative searches

The seven nonconstant reduced abscissas were each tested for $1\le b\le10^8$ at first coefficient eight. There are 941 linear hits including the repeated-coefficient parameter 8. All higher-degree hits in this interval have $b=8$. Across the 20 parameter progressions of the three extra inputs, the first 200,000 indices per progression gave 603,999,245 tests of 152 candidate marks after excluding the defining control and degenerate starting parameters. All failed a verified prime-square condition. The 60 common 36,45 Pell coefficients were also used in both slots $a,b$ across all ten representatives and 1,500 unit steps in each direction, giving 105,630,000 distinct-coefficient tests and no surviving candidate. The largest of the 60 coefficients has 149 decimal digits. These finite results apply to their stated families and ranges.
