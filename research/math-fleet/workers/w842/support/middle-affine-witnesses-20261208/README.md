# Explicit colorings for 837 middle-range exceptions

Each [witness row](affine-witnesses.json) is $(m,c,h,a,b,r,q)$. The first two entries range over the [837 specified pairs](https://github.com/tharunekam/math-work/blob/f3b95a11d723855a9e3901a3460e3907447c60d6/research/math-fleet/workers/w842/support/twin-path-middle-20261208/residuals.json) on 16 distinct targets. The [checker](verify-affine.py) verifies every row by integer arithmetic.

Use finite vertex classes $A,B$ of sizes $a,b$ and an infinite tail. Give the $ab$ cross edges distinct private colors. Assign $h$ other colors surjectively to the four constant edge roles tail–tail, $A$–tail, $B$–tail and $A$–$A$. The $B$–$B$ edges use a disjoint palette of $r$ colors. Set $L=m-h-r$ and $t=\lceil L/a\rceil$. We arrange that every $t$ vertices of $B$ see all $r$ colors, as in the [two-class construction](../../paired/large-target-sieve/affine-strip/TWENTY-FIVE.md).

The full palette has $h+ab+r=c$ colors. Suppose an infinite subset using $m$ colors includes $x$ and $y$ vertices of the two classes. Then $xy\ge L$. Since $\max(a,b)<L$, each class supplies at least two vertices, all four constant roles appear, and $y\ge t$. All $r$ internal colors appear. Hence $xy=L$, which the verifier rules out for every $1\le x\le a$ and $1\le y\le b$.

When $q=0$, use one internal color. When $q>0$, the verifier tests primality, $q<t$, $q<b\le q^2$, and $r\le q+1$. Choose $b$ points in the affine plane of order $q$ and map its $q+1$ directions onto the $r$ colors. In every direction there are $q$ parallel lines, so every $t$-set contains an edge of that direction. When $q=-1$, color internal edges independently and uniformly. The strict inequality
$$
 \binom bt\,r(r-1)^{\binom t2}<r^{\binom t2}
$$
makes the probability that some $t$-set misses any color less than one. The 837 witnesses use these cases 14, 730 and 93 times respectively.
