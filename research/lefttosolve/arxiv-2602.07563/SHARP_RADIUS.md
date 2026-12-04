# The optimal uniform zero-free radius of the rank-four matching numerator

Let $N(m,n,z)$ be the rank-four numerator with integer coefficients obtained by clearing the positive normalization in the [KSL/Machina Mathematica polynomial](https://ideosphere.ai/papers/wastlund-zerofree-v2.pdf). The companion [symbolic identification](ALGEBRA_BRIDGE.md) derives this polynomial from Wästlund's division-free recurrence. For every **real** $m,n\ge4$ put $u=4z/(mn)$.

**Theorem.** The largest common open disk in $u$, centered at zero and containing no zero of $N$ for any such parameters, has radius
$$ r_* =1.075307177644499\ldots. $$
It is the unique root in $[43/40,431/400]$ of
$$
 p(r)=864-3048r+4380r^2-3307r^3+1404r^4-324r^5+32r^6.
$$
The square $m=n=4$ has a zero **at** $u=r_*$. If at least one parameter is larger than four, the *closed* disk of that radius is zero-free. In particular the slightly smaller closed disk $|u|\le43/40$ works for every real pair, including the square. This is a theorem about the numerator. It does not remove or move the matching transform's pole at $u=1$.

## 1. Finite polynomial test

Set $M=m-4$, $V=n-4$. For any positive real $r$ the Cayley polynomial is
$$
 H_r(s)=\frac{4^6}{(mn)^4}(1+s)^6
 N\!\left(m,n,\frac{r mn}{4}\frac{s-1}{s+1}\right).
$$
Its coefficients $a_0,\dots,a_6$ are in descending order. Every coefficient lies in $\mathbb Z[M,V,r]$ with degree at most six in each variable: for each nonzero monomial $m^i n^j z^k$ of $N$, $0\le i+k-4,j+k-4,k\le6$. The symbolic script checks this for all 273 monomials.

Write $D_i$ for the leading $i$-by-$i$ Hurwitz determinant of this coefficient sequence, for $1\le i\le6$. Its degree in each variable is at most $6i$. Positive $a_0,D_1,\ldots,D_6$ imply that all zeros of $H_r$ have strictly negative real part by the strict Hurwitz criterion. For $u\ne r$ the inverse map $s=(r+u)/(r-u)$ has real part $(r^2-|u|^2)/|r-u|^2$. The exceptional point $u=r$ is covered by $a_0=4^6 N(m,n,r mn/4)/(mn)^4$.

At $r=43/40$, direct exact polynomial arithmetic gives strictly positive coefficients on the *entire* rectangular support of each of these seven polynomials in the nonnegative offsets $M,V$. An independent reconstruction from 343 exact queue evaluations, guarded by proved degree bounds, gives the same polynomials using direct cofactor determinants. The count of checked coefficients is $49+49+169+361+625+961+1369=3583$. This proves the stated rational closed disk without rounding.

## 2. Transporting signs to the exact extremal radius

For the square, $N(4,4,4r)$ is a positive constant times the displayed $p(r)$. The signs at $43/40$ and $431/400$ are positive and negative. Shift the polynomial derivative to $43/40$ and bound each nonconstant term in absolute value over the initial interval: the resulting upper bound is $-536157329661/80000000000<0$. There is precisely one root there.

Only $a_0$'s constant coefficient in $M,V$ can vanish at this root. To certify all others, no floating-point calculation or evaluation in an approximate algebraic number field is needed. For a polynomial in $(M,V,r)$ define the weighted coefficient mass to be the sum of the absolute coefficients times $2^k$ for exponent $k$ of $r$. The mass is submultiplicative. Writing $c_{ijk}$ for the coefficients of $N$, a common bound on the masses of the seven Cayley coefficients is
$$
 T=2^6\sum_{ijk}|c_{ijk}|\,4^{6-k}2^k 5^{i+j+2k-8}.
$$
Indeed the two shifted powers $(M+4)^{i+k-4}$ and $(V+4)^{j+k-4}$ have coefficient sums given by the displayed powers of five; the combined coefficient mass of $(s-1)^k(s+1)^{6-k}$ is at most $2^6$.

Leibniz expansion bounds the mass of $D_i$ by $i!T^i$. For any single coefficient in $M,V$, its derivative in $r$ on $[0,2]$ is at most its degree times its mass in absolute value. Thus $L=36\cdot6!T^6$ bounds *every* derivative needed here, also that of the leading coefficient's terms. Exact rational bisection gives $b<r_*<c$ with $L(c-b)\le1/16$. The included receipt gives $b,c,T,L$ in full.

At $r=b$, exact polynomial arithmetic certifies that every coefficient of $a_0$ except its constant coefficient, and every coefficient of all six $D_i$, exceeds **one**, after undoing the content and denominator rescalings. There are no missing monomials: each degree-$d$ bound has its full $(d+1)^2$ terms at $b$. By the mean value theorem all 3,582 coefficients stay strictly positive throughout $[b,c]$. The omitted coefficient, the square value of $a_0$, remains positive for $b\le r<r_*$ and vanishes at $r_*$.

Accordingly every closed disk of radius $r\in[b,r_*)$ is zero-free throughout the full real quadrant. Their union gives the open disk of radius $r_*$. At the endpoint itself the leading coefficient remains strictly positive whenever $M>0$ or $V>0$; its nonconstant coefficients include the linear monomials in both variables. All six determinants remain strictly positive there. This gives the closed extremal disk away from the square. The actual square zero at $r_*$ precludes *every* larger common open disk.

## 3. Scope and attribution

Wästlund formulated the arbitrary-rank integral conjecture. The KSL/Machina Mathematica release gave the integer rank-four polynomial result at unit radius, a staircase of real-parameter regions at that radius, and a real square zero between $4.3$ and $4.31$ in its unscaled variable. Its polynomial and square bracket are prior work. The fleet's earlier W08 certificate used Newton differences in the two *integer* dimensions to prove the unit disk for sizes four, five and six. This argument uses positivity of ordinary monomials on the full real quadrant, enlarges the disk, and determines the exact extremal radius of the rank-four polynomial. No claim of comprehensive publication priority is made. The determinant scripts, rational isolator and independent review are exact ordinary proofs; they are not an official Lean check of the registered all-rank conjecture.
