# The sharp numerator disk at rank six, for every real board dimension

Put $u=6z/(mn)$. For all real $m,n\ge6$, the numerator of the rank-six
matching recurrence has no zero in $|u|<r_6$, where
$$r_6=1.0278442656942166\ldots.$$
The only zero on the closed common disk across the whole family is the
simple, positive zero at $u=r_6$ on the $6\times6$ board. Thus the
uniform radius is sharp, including for integer board dimensions.
The square denominator has no pole between $1$ and $1+1/24$, so this
extremal numerator zero is a zero of the rational transform itself.

## Radius and numerator identification

The number $r_6$ is the unique zero in $(1027/1000,1028/1000)$ of the
primitive square polynomial. Its coefficients, in ascending order, are

    1620000000, -15165900000, 65616156000, -174095170560,
    316962860000, -419811608250, 418399725570, -320045770712,
    189834468056, -87521249032, 31185356781, -8453349540,
    1690583211, -235778688, 20516976, -839808.

Start from the original triangular recurrence and form the product $Q$ of
its 21 off-diagonal pivots. [rank6_coefficients.py](rank6_coefficients.py)
reconstructs $P=Q L_{6,6}$ by exact prefix-product elimination, cancelling
the six auxiliary diagonal factors $n-6+i$. It verifies the denominator
identity and the constant term $P(m,n,0)=Q(m,n,0)$. In the following use
$$V(M,N,u)=6^{15}(mn)^{-6}P(m,n,mnu/6),\qquad M=m-6,\quad N=n-6.$$
The scalar factor is positive. Its expansion has degree at most 15 in
each variable. Symmetry in $M,N$ is checked. An independent scalar
implementation of the recurrence compares the coefficient table with
the exact solution at a determining $16\times16\times16$ grid. Direct
Taylor estimates give strict decrease of the square polynomial on the
isolating interval, and exact rational endpoint signs are opposite.

## A certificate on the entire circle

For a radius $r$ put
$$A(s)=(s+1)^{15} V(M,N,r(s-1)/(s+1))=\sum_{j=0}^{15}a_j s^j.$$
At $s=it$, the corresponding $u$ runs over the circle $|u|=r$ except
the point $u=r$. Its squared modulus is a real polynomial in $t^2$:
$$|A(it)|^2=\sum_{j=0}^{15} C_j(M,N)t^{2j},\qquad
 C_j=\sum_s(-1)^{j+s}a_s a_{2j-s}.$$
Indices outside the range $0,\ldots,15$ are zero. Each $C_j$ has
separate $M,N$ degrees at most 30. The last one is $V(M,N,r)^2$.

At the algebraic radius $r_6$, the exact inequalities are:

- For $j=0,\ldots,14$, **all $15\cdot31^2=14,415$ coefficients** of the $C_j$ are strictly positive.
- Of the $16^2$ coefficients of $V(M,N,r_6)$, all 255 nonconstant ones are strictly positive. Its constant coefficient is zero by definition of the radius.

Consequently the squared modulus is positive for every finite $t$
and every $M,N\ge0$. At the missing real boundary point $u=r_6$,
the numerator is strictly positive except at $M=N=0$; the positive pure
$M$ and pure $N$ terms cover the axes.

## How the signs at the algebraic radius are certified

Write $c_{abk}=[M^aN^bu^k]V$ and set
$T=2^{15}\sum|c_{abk}|2^k$. For $0\le r\le2$ the sum of the absolute
values of all coefficients of all $a_j$ is at most $T$, and the sum for
their derivatives is at most $15T$. Indeed, the coefficients multiplying
each $r^k$ come from $(s-1)^k(s+1)^{15-k}$, with absolute sum at most
$2^{15}$. Each product coefficient in a $C_j$ therefore has derivative
bounded by $30T^2$.

Rational bisection (with exact signs at both ends) gives $l<r_6<h$.
At $l$ every coefficient of the $a_j$ is rounded down on a $1/B$ grid
with $B=2^{192}$. The total absolute rounding error across the
$E=16^3$ slots is at most $E/B$. The absolute uncertainty in any computed
coefficient of any $C_j$ at $r_6$ is at most
$$30T^2(h-l)+2TE/B+(E/B)^2.$$
For a coefficient of $V(M,N,r_6)$ the uncertainty is at most
$15T(h-l)+1/B$. Every asserted strict inequality is compared against
these rational errors before acceptance. The integer polynomial products
use signed, nonaliasing bivariate packing: the exponent is $a+31b$
and the 623-bit digit is wider than twice the square of the complete
absolute coefficient sum on the integer grid. Each decoding checks
that the terminal carry is zero.

[check_rank6_sharp.py](check_rank6_sharp.py) writes the exact minima,
transport bounds and rational bracket to
[RANK6_SHARP_COEFFICIENTS.json](RANK6_SHARP_COEFFICIENTS.json).
[check_rank6_circle.py](check_rank6_circle.py) also verifies strict
positivity of all $16\cdot31^2$ squared-modulus coefficients directly
at each of $1,51/50,41/40$, without any rounding or radius transport.

## Why this counts all interior zeros

At physical dimensions $(7,7)$ a direct exact Routh table gives no
numerator roots in the closed normalized disk of radius $257/250$,
which strictly contains $r_6$. The nonnegative parameter quadrant with
its origin removed is path connected. Along a path from $(M,N)=(1,1)$
to any other nonsquare point the polynomial varies continuously and
never vanishes on the circle of radius $r_6$, by the coefficient
certificate. The argument principle keeps the count of interior zeros
constant, hence zero. On the square, a second exact Routh table counts
one root in the larger disk $|u|\le257/250$. The simple root $r_6$
accounts for it. Thus no square zero was missed in the interior or on
the boundary. Both Routh tables have no zero pivot and their leading
coefficients exclude the missing Cayley point at the test radius.

[check_rank6_witness.py](check_rank6_witness.py) reproduces both tables
and the 4,096 interpolation identities. This is an ordinary exact
algebraic proof with reproducible arithmetic certificates. It does not
prove the unrestricted all-rank conjecture or the integral-to-recurrence
identity, and it is not an official Lean verdict.

    python check_rank6_circle.py 1 51/50 41/40
    python check_rank6_sharp.py
    python check_rank6_witness.py
