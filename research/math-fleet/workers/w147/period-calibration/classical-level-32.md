# A rank-zero calibration of the registered period

For the minimal curve `32.a3`, the normalized period in the registered formula is
the integral over both real components. The discriminant of the displayed model
$y^2=x^3-x$ is 64 and is already minimal. There is one real place over the
rationals. Huber, Liu, McLaughlin, Ye, Yuan and Zhang evaluated the central
L-value of the associated weight-two newform as $B(1/2,1/4)/8$. These facts
give an exact paper-level test of the coefficient convention. [Level-32 calculation, Section 3](https://www.emis.de/journals/SIGMA/2018/090/sigma18-090.pdf) · [Curve and arithmetic invariants](https://www.lmfdb.org/EllipticCurve/Q/32/a/3)

## Relating the registered integral to the beta value

The polynomial used by the registered real-place factor is $4(x^3-x)$.
The positive intervals are $(-1,0)$ and $(1,\infty)$. The endpoints are
null sets and the inverse square root vanishes on the complement under Lean's
real square-root and inverse conventions. The external factor of two cancels
the square root of four. Substitute $x=-t$ on the bounded component and
$x=1/t$ on the unbounded component. Each component contributes the same
integral. Substituting $u=t^2$ gives

$$
\Omega=2\int_0^1\frac{dt}{\sqrt{t(1-t^2)}}
      =\int_0^1 u^{-3/4}(1-u)^{-1/2}\,du
      =B(1/4,1/2).
$$

The curve corresponds to $f(z)=\eta(4z)^2\eta(8z)^2$. Section 3 of the cited
paper computes its Mellin integral exactly. Symmetry of the beta integral
therefore gives $L(E,1)=\Omega/8>0$. The independent arithmetic factors
listed for this curve are regulator 1, Tamagawa product 2, rational torsion
order 4 and base discriminant 1. In the registered leading-term equation
these factors require a Sha cardinality of one. Identifying that cardinality
for the registered cocycle quotient needs its own proof. [Isogeny class and modular form](https://www.lmfdb.org/EllipticCurve/Q/32/a/)

## Independent rational enclosures

The executable checker computes $a_p$ by counting the affine solutions over
each odd prime field needed through 128 and including the point at infinity.
At 2 the local Euler polynomial is 1. The good prime-power recurrence and
multiplicativity provide all 128 coefficients. For conductor 32 and root
number $+1$, the central Mellin expansion is
$2\sum_{n\ge1} (a_n/n)q^n$, with $q=\exp(-\pi/(2\sqrt2))<1/3$. The good-prime
Hasse bound gives $|a_n|\le d(n)\sqrt n\le2n$, including prime powers by
the two roots of the Euler polynomial. The omitted tail after 128 is at most
$4(1/3)^{129}/(1-1/3)$. [Central exponential expansion, Chapter 13](https://wstein.org/edu/Fall2002/124/stein/main-05-2003.pdf)

A second calculation evaluates the geometric integral. Setting $t=s^2$
in the first integral above gives $\Omega=4\int_0^1(1-s^4)^{-1/2}ds$.
The substitution $v=\sqrt2 s/\sqrt{1+s^2}$ converts it to $2\sqrt2 K(1/\sqrt2)$.
The complete elliptic integral's binomial series yields

$$
\frac{\Omega}{8}=\frac{\pi}{4\sqrt2}
 \sum_{j\ge0}\frac{\binom{2j}{j}^2}{32^j}.
$$

Each term of the sum is at most $2^{-j}$. The tail after $j=240$ is at
most $2^{-240}$. All computations use rational outward rounding, exact
integer square roots, Machin's arctangent formula, alternating exponential
sums and these explicit tail estimates. The two enclosures agree through
the reported 60-place interval. The special-value identity is the previously
published analytic result. The arithmetic replay checks the exact normalization,
coefficient reconstruction and size of the tails. [Checker](https://github.com/tharunekam/math-work/blob/e33bc438182ff9e16c5918b21cef0e25d4fcab97/research/math-fleet/workers/w147/period-calibration/check_32a3.py) · [Exact interval endpoints](https://github.com/tharunekam/math-work/blob/43bbb8eb3d6fdca1a467085bf84d213d127cde18/research/math-fleet/workers/w147/period-calibration/intervals.json)
