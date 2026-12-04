# Direct algebraic certificate on the entire sharp rank-six disk

The rank-six theorem in [RANK6_SHARP.md](RANK6_SHARP.md) also has a proof
that neither counts complex roots nor invokes continuity in the dimensions.
It checks **216,225 strictly positive coefficients** on the whole closed
right half-plane after the same Cayley change of variable. This variant
is suited to verification by a real ordered-field kernel.

Use the notation of the sharp theorem. Write $s=x+it$ with $x\ge0$.
For $n=q+2j\le28$ the coefficient of $x^q t^{2j}$ in $|A(s)|^2$ is
$$H_{n,j}=\sum_{p+v=n}a_pa_v
  \sum_b(-1)^{j+b}{p\choose 2j-b}{v\choose b}.$$
This follows by multiplying the two binomial expansions for $A(x+it)$
and $A(x-it)$; the odd terms in $t$ cancel. There are 225 eligible
$(n,j)$ and each $H_{n,j}$ has 961 monomials in the dimension offsets.
Every one of these coefficients is strictly positive. In particular
the total constant coefficient is positive at every $M,N\ge0$.
The two top homogeneous pieces do not need an approximate sign test:
they are exactly
$$2a_{15}a_{14}x(x^2+t^2)^{14}\quad\text{and}\quad
a_{15}^2(x^2+t^2)^{15}.$$
The sharp endpoint certificate gives $a_{15}\ge0$; a separate interval
comparison of all coefficients gives $a_{14}>0$. Both pieces are
therefore nonnegative on the closed half-plane. All remaining terms are
nonnegative, and their constant term is strictly positive. Hence
$|A(s)|^2>0$ at every finite $s$ with $\Re s\ge0$.

For $|u|\le r_6$, $u\ne r_6$, put $s=(r_6+u)/(r_6-u)$. Then
$\Re s=(r_6^2-|u|^2)/|r_6-u|^2\ge0$, and $u=r_6(s-1)/(s+1)$.
Nonvanishing follows. The endpoint $u=r_6$ is treated by the previously
checked coefficients of $a_{15}$: it vanishes just for the square.
The derivative on the isolating square interval proves simplicity.

[check_rank6_halfplane.py](check_rank6_halfplane.py) verifies the signs by
signed integer packing. In each block it compares the minimum recovered
coefficient against $\binom{n}{2j}$ times the previously proved absolute
coefficient error: Vandermonde's identity bounds the unsigned binomial
weight for this block by $\binom{n}{2j}$. Packing uses a wider digit
than twice $2^{30}$ times the square of the total absolute integral-grid
coefficient sum, so the additional integer weights cannot carry into a
neighbor. The smallest exact integer in each block is preserved in
[RANK6_HALFPLANE_COEFFICIENTS.json](RANK6_HALFPLANE_COEFFICIENTS.json).
The Cayley half-plane is in the new variable $s$; this does not assert
absence of all numerator zeros in the physical half-plane $\Re u\le1$.

    python check_rank6_halfplane.py
