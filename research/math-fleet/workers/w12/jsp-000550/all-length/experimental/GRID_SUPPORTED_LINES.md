# Rational lines supported on the length-five grid

On $aF(y)=bF(x)$ every rational line meets the curve in five finite
points counting multiplicities. Indeed the five points at infinity
have slope satisfying $a t^5=b$, and no allowed ratio is a rational
fifth power. For the line at infinity itself the intersections are not
in the finite grid. Apart from the ten vertical and horizontal grid
lines, the complete list of rational affine lines all of whose
intersection points lie in the 25-node grid is as follows.
The lines $y=x$ and $y=-x$ occur for all seven ratios. The extra
possibilities are listed here.

| $b/a$ | Additional lines | Contact |
|---|---|---|
| $2$ | $y=2x$ | Triple at $x=0$, simple at $x=\pm1$ |
| $4$ | $y=-x+d$, $d=\pm1$ | Double at $x=-d$, three simple intersections |
| $3/2$ | $y=-x+d$, $d=\pm1$ | Double at $x=0$, three simple intersections |
| $3,6,12,4/3$ | None | |

A nonvertical supported line either contains two distinct grid nodes
or is the tangent at a single grid node. The script enumerates every
pair of distinct nodes with unequal abscissae, then also the tangent
slopes $bF'(x)/(aF'(y))$ at all 25 nodes. For each candidate $y=t x+d$,
it forms the degree-five polynomial $aF(tX+d)-bF(X)$ with rational
coefficients and divides out every grid intersection with full
multiplicity. Support holds precisely when the remainder is constant.
Vertical lines are immediate. The receipt gives the constant and
all node multiplicities for every accepted line.

A second checker builds the integer incidence matrix with these lines
as rows, finite grid nodes as columns, and intersection multiplicity
as entry. Unimodular row and column elimination uses only unit pivots
until a zero submatrix remains. The Smith diagonal has as many unit
entries as the number of lines minus one and no other nonzero entries.
The one relation is the sum of the original five row lines minus the
sum of the original five column lines. Therefore, over every modulus,
no additional product of these lines has all grid multiplicities
divisible by that modulus, except those obtained from obvious powers
and this original product identity. This includes the two extra
tangent lines at ratios $4$ and $3/2$.

    python3 classify_grid_lines.py > grid-lines.json
    python3 verify_grid_line_lattice.py > grid-line-lattice.json
