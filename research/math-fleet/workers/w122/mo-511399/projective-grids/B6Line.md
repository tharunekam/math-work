# The fourth input on a quadratic sequence of free parameters

For $a=8$ and positive $b\ne8$, set $c=576b^3+432b^2+105b+8$. The cubic family gives the three positive inputs $3$, $6$, and $72b^2+54b+13$. A fourth input occurs for every positive integer $k$ on each of the two sequences
$$
 b=3k(16k+3),\qquad b=3k(16k-3).
$$
It is $x=24b+10$. Indeed $cx+1=(bx+1)(24b+9)^2$ and $8x+1=9(32k\pm3)^2$. The square root at this input is $3(32k\pm3)(bx+1)(24b+9)$. Dividing the coefficients by $g=\gcd(8,b)$ multiplies these four inputs by $g$.

The two sequences comprise all positive parameters for this extra input. If $192b+81=s^2$, then $s=3w$ and $w^2\equiv9\bmod64$. The positive solutions to that congruence are $w\equiv3,29\bmod32$.

## Integral multipliers

For every $b$ write $L=24b+9$. The identity $c=bL^2+24b+8$ implies $c/b<(L+1)^2$. If $x>0$ and $(cx+1)/(bx+1)=\ell^2$ with a positive integer $\ell$, then $\ell\le L$. When $\ell\le L-1$, monotonicity gives
$$
x\le\frac{(24b+8)^2-1}{48b^2+41b+8}<12.
$$
When $\ell=L$, the equation gives $x=24b+10$.

Suppose also that $8x+1$ is an integer square and $gx$ is integral. Each remaining $x<12$ has the form $(s^2-1)/8$ with $2\le s\le9$. The values $s=5,7$ give the unconditional inputs $3,6$. For every other candidate write $x=n/d$ in lowest terms. Integrality of the multiplier implies
$$
nb+d \mid 8(n-3d)(n-4d)(n-6d).
$$
This follows by multiplying $cn+d$ by $n^2$ and reducing modulo $nb+d$. Enumerating all divisors of the six resulting nonzero integers gives no additional parameters. Thus the two unconditional inputs and the quadratic parameter sequences exhaust this specified integer-multiplier condition. General square-producing inputs may have other square classes.

## The two shifts in the wider family

With the notation of [GeneralChebyshevFamilies.md](GeneralChebyshevFamilies.md), one has $Ac=t^3-3t-B$ and $Ab=t-B$. For the multiplier $t\pm3$, the rational candidate is
$$
x_\pm=\frac{A(t\pm4)}{(B\mp6)t\pm4B}.
$$
The denominator divides $24gA$ whenever $gx_\pm$ is integral. For $B>6$ in the plus case or $B\ge3$ in the minus case, positivity therefore implies $b<24g/(B\mp6)$. For $B<6$ the plus denominator is negative for positive $b$. Outside the exceptional $B=6$ plus case, exact enumeration for $3\le B\le198$ and $1\le b\le192$ gives two positive integral primitive inputs. They are $1$ for $(B,a,b)=(4,4,1)$ and $55$ for $(8,4,1)$. Their first factors are $5$ and $221$, so neither gives a square.

## Intersection with the Pell input

Simultaneously requiring the additional fixed input $4$ yields
$$
27w^4-198w^2+299=704z^2,\qquad 64b=3(w^2-9).
$$
Then $X=297w^2$ and $Y=26136wz$ satisfy $Y^2=X^3-2178X^2+976833X$. The integral change $x=(X-725)/4$, $y=(Y-X+721)/8$ lands on the minimal model with coefficients $[1,-1,1,-37775,-867644]$. Here $w$ is odd, so both transformed coordinates are integral.

Cremona's curve 325611h2 has rank two and recorded integral abscissas $-118,-26,212,239,487,784,3359,9650$. A positive parameter in the quadratic family requires $w\ge29$, hence $x\ge62263$. The table contains no such abscissa. Its documentation describes the list as expected to be complete. An independent proof of the full quartic exclusion requires a separate certificate. [Cremona elliptic curve data](https://johncremona.github.io/ecdata/)

The stock Lean 4.33.1 compiler accepted and reimported all 15 identities in this module and all 15 in the general family module. Each theorem’s reported axioms were checked individually in run 47597140354. [Kernel receipt](b6-chebyshev-kernel-receipt.json) [ChebyshevSix.lean](../ChebyshevSix.lean) The finite divisor enumerations and the tabulated curve and basis are recorded in [b6-line-receipt.json](b6-line-receipt.json).

## Finite searches for a fifth input

For each sign, the search checked every $1\le k\le100000$ and every primitive input $1\le x\le8192$. It recovered each constructed moving input inside the interval. No additional input survived exact checking. The 200,000 distinct parameters supplied 1,638,000,000 input tests outside the two fixed marks. [Quadratic parameter receipt](b6-quadratic-parameter-receipt.json)

Across the 21 four-input curves from the larger free-parameter search, a separate calculation tested all 229 square classes already represented by a known input under each of the three coefficient choices. It tested positive square parts through 250,000. The only additional input was 237629 for $(1,11,316075)$, with square root 215993943360. This fifth input had previously been classified independently. [Retained square-class calculations](free-b-retained-squareclasses.json)

The certified Thue descent subsequently classified the full intersection quartic. Its only integer solutions have $w=\pm3$ and $z=\pm1$, so every positive parameter in the fourth-input family lacks the optional input 4. The proof accounts for all 32 Thue targets. [Descent and certificate](../b6-thue/Descent.md) [Exact output](../b6-thue/certified-result.json)
