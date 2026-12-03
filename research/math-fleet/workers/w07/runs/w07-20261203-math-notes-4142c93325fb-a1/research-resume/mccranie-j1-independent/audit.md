# Independent review of the McCranie $j=1$ exclusion

The argument excludes all $j=1$ candidates in the reduced branch $M=p^2r^2$, $p<r$ odd primes, $d=(k+1)(p+r-1)-pr>0$, and odd $k\ge3$. The bound is uniform in $d$. The root descent, its two terminal families and the finite tail calculation all pass independent checks. The original conjecture remains open.

## Entry conditions

The preceding positive-defect reduction supplies odd $1\le d\le k$. For $j=1$, put $w=p+r-1=(k+2)d+3k+1$, $v=pr=(k+1)w-d$, and $D=kd+(d+1)^2$. Then
$$
 C=D/k\le d+(d+1)^2/d\le5d\le5k.
$$
The inequality $k^{15}<2C^5$ for an Euler exponent $e\ge5$ would imply $k^{10}<2\cdot5^5<3^{10}$. This leaves $e=1$, when $D\mid P(k)$ for $P(k)=(k+1)v^2-k+1$.

The special case $d=1$ has $D=k+4$ and $(r-p)^2=4(k+2)$, so $k+2$ is a square. The Euler numerator reduced modulo $D$ equals $-4327$. Trial division through 65 proves 4327 prime. Hence $k+4=4327$, whereas $65^2<4325<66^2$.

## Descent and reversal

The integer $h=p-k-1$ satisfies $1\le h\le k$. The upper bound follows from $d>0$, which gives $1/p+1/r>1/(k+1)$ and hence $p<2(k+1)$. The sum and product of $h$ and $r-k-1$ are $(d+1)k+2d$ and $k(k+1)-d$. Thus
$$
 F(k,h)=k^2+h^2-(d+1)kh+k-2dh-d=0.
$$
The two possible coordinate changes are $k'=(d+1)h-1-k$ and $h'=(d+1)k+2d-h$. They are integer involutions by the monic quadratic formulas. For $x\ge1$, $F(x,x)=-(d-1)x^2-(2d-1)x-d<0$. At any strictly positive solution the two coordinates differ. In the quadratic for the **larger** coordinate, its two roots lie on opposite sides of the smaller coordinate. Flipping it therefore either leaves the positive quadrant or strictly decreases the maximum positive coordinate. This integer descent terminates.

The first nonpositive coordinate cannot be $h'=-s<0$. In $F(k,-s)$, the terms $k^2+[(d+1)s+1]k+s^2+(2s-1)d$ are all positive. Nor can $h'=0$ since $d=k(k+1)$ is even. For a terminal $k'=-s$, the equation is
$$
 h^2+[(d+1)s-2d]h+s^2-s-d=0.
$$
For $s\ge3$ the left side is at least $1+(d+3)+6-d>0$. For $s=0$, $(h-d)^2=d^2+d$ lies strictly between consecutive squares. For $s=1$, the equation is $(h+1)(h-d)=0$. For $s=2$, it requires $d=(h+1)^2+1$. This accounts for every terminal vertex. The predecessor of a terminal vertex must change the nonpositive $k'$, since it was the first departure from positive coordinates.

Put $t=h$ at the terminal. Family A has $d=t$ odd, $t\ge3$, and $k_0=-1$. Family B has $d=(t+1)^2+1$ and $k_0=-2$. Here odd $d$ forces odd $t\ge1$. The first positive value is $k_1=(d+1)t-1-k_0>t$. Starting at any $k>h>0$, the forward $h$-flip gives a new $h>k$, then the $k$-flip gives a new $k>h$, since $d\ge3$. Flipping the other coordinate returns to the preceding vertex. Thus the two chains include every positive solution with $k>h$. The intermediate $h>k$ vertices cannot have the prime-compatible bound $h\le k$. Equal coordinates have already been excluded. In particular, divisibility or primality filters may be applied only after generating the chain, since intermediate $k$ values can be even.

## Independent arithmetic certificate

Write $a=d+1$. At a positive stage $a h_i=k_i+k_{i-1}+1$. Eliminating $h_i$ from
$$
 h_{i+1}=a k_i+2d-h_i,\qquad k_{i+1}=a h_{i+1}-1-k_i
$$
gives the independent one-variable recurrence
$$
 k_{i+1}=(a^2-2)k_i-k_{i-1}+2da-2.
$$
The multiplier $a$ is even, so $k_{i+1}\equiv k_{i-1}\pmod2$. A has odd $k$ at even stages, and B has odd $k$ at odd stages.

In the symbolic numerator $P(X)$, let $V(X)=(X+1)((X+2)d+3X+1)-d$. From $d k\equiv -(d+1)^2\pmod D$ and $D\mid P(k)$, multiplication by $d^5$ gives $D\mid H(d)=-d^5 P(-(d+1)^2/d)$. This step requires only integer congruences. Direct substitution gives a short integer computation of the same polynomial,
$$
 U=d^2+d+1,\quad W=d^3+3(d+1)^2,\qquad
 H=U(UW-d^3)^2-d^4(d^2+3d+1).
$$
Indeed $X+1=-U/d$, $(X+2)d+3X+1=-W/d$ and $V=(UW-d^3)/d^2$ at the specified $X$. The positive coefficients displayed in the original certificate give $H(d)>0$ on the required domain.

In A, $k_i(t)$ is monic of degree $2i$, and $D_i=d k_i+(d+1)^2$ is monic of degree $2i+1$. In B their degrees are $4i-1$ and $4i+1$. These follow by induction in the scalar recurrence. The polynomial $H(d(t))$ has degree 12 in A and 24 in B.

The independent checker evaluates $D_6-H$ on consecutive integers starting at the first admissible $t_0$, then takes forward differences. For a polynomial $G$ of degree $m$,
$$
 G(t_0+n)=\sum_{j=0}^m \Delta^jG(t_0)\binom nj,\qquad n\ge0.
$$
All 14 differences in A and all 26 in B are positive, including the zeroth differences 10,089,760 and 434,521,027. This excludes stage six for every allowed parameter, and all later stages by strict chain growth. The same forward-difference test proves strict increase of each $D_i(t)$ used in the finite cutoffs.

For each surviving early stage the checker reconstructs the integer coefficients of $D_i$ and $H(d(t))$ from their Newton interpolation values. It builds the full Sylvester matrix of these two polynomials and computes its determinant by fraction-free integer elimination. With $m=\deg D_i$, $n=\deg H$, the columns represent $x^jD_i(x)$ for $0\le j<n$ and $x^jH(d(x))$ for $0\le j<m$. If $D_i(t)\mid H(d(t))$, left multiplication by $(1,t,\ldots,t^{m+n-1})$ vanishes modulo $D_i(t)$. Right multiplication by the adjugate gives $D_i(t)\mid\det A$ from the first component. This proof applies to composite $D_i(t)$ as well.

| Stage | Absolute determinant | All remaining odd $t$ | Count | Smallest observed $P(k)\bmod D_i(t)$ |
|---|---:|---|---:|---:|
| A2 | 1,239,397 | 3 through 15 | 7 | 51 |
| A4 | 84,516,507,361,537 | 3 through 33 | 16 | 93,263 |
| B1 | 1,349,563 | 1 through 15 | 8 | 12 |
| B3 | 12,620,031,313,250,356,228 | 1 through 27 | 14 | 30,912 |
| B5 | 3,446,843,007,192,267,457,902,813,003,569,259,427,943 | 1 through 75 | 38 | 7,943,772 |

Each interval ends immediately before the first odd $t$ for which $D_i(t)>|\det A|$. For all 83 remaining parameters the checker reconstructs $v=(k+1)((k+2)d+3k+1)-d$ and directly tests the original Euler numerator $(k+1)v^2-k+1$. Every remainder is nonzero. This supplies the final contradiction independently of the primary certificate's test of $H\bmod D_i$.

Run `python3 verify_independent.py` from this directory to reproduce `verification.log`. The checker requires only the Python standard library. This audit checks the integer argument and finite algebra. A formalization of the entire descent and its certificates remains open.
