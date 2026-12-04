# Complete exclusion of the singular two-chord fiber

This is an auxiliary result about the two-chord construction, not a proof of the unrestricted nine-cube problem. The rational-point classification below was computed by Magma; it is not Lean kernel checked.

## Algebraic reduction

At the singular parameter `z=-1/3`, let `t>0`, `u=t^3`, and define `q` by

    q^3 = (10t^3-7)/(t^3+2).

Positivity of this canonical family and the conic equation imply `3/4 <= t^3 < 1`, hence `q>0`. Put `r=tq`, `T=t^3`. The equation is equivalent to

    10T^2-(r^3+7)T-2r^3 = 0.

Therefore `Y=20T-(r^3+7)` gives a rational point on

    C: Y^2 = r^6+94r^3+49.

This identity follows by expanding the quadratic equation, so every candidate in the stated fiber maps to C. Since t and q are finite and positive, r is finite and strictly positive.

## Complete computer-assisted classification

The official public Magma calculator, version 2.30-1, returned:

- Jacobian rank bounds: 1,1.
- Full Mordell-Weil group: Z/3 + Z/3 + Z.
- Both finite-index and proven-full-group flags: true.
- Infinite-order generator in Magma's representation: `(x-1, x^3-13, 2)`.
- Chabauty with this generator and base point `(1,12,1)` returned exactly
  `(0, +/-7, 1)`, `(1, +/-12, 1)`, `(1, +/-1, 0)`.
- Independently calling `PointsGenus2(C:Fast:=true)` returned the same six points and `complete=true`.

The Magma handbook documents that Chabauty returns every rational point when the Jacobian has rank one. The explicit Mordell-Weil computation proved that hypothesis and saturation, rather than assuming a conjectural analytic rank. No GRH or BSD bound was supplied.

Primary method documentation:
https://magma.maths.usyd.edu.au/magma/handbook/text/1620
https://magma.maths.usyd.edu.au/magma/handbook/text/1618
https://magma.maths.usyd.edu.au/magma/handbook/text/1613

Exact submitted programs and unedited API responses:
`singular-rational-points.m`, `singular-rational-points-response.json`,
`singular-chabauty.m`, `singular-chabauty-response.json`.

The API endpoint `https://calculator.magma-maths.org/execute` and JSON `code` field are published by the official https://magma-maths.org/calc/ frontend. These records are ordinary computational evidence, not an official LefttoSolve checker receipt.

## Consequence for the cube construction

The only finite positive r in the complete list is r=1. Its quadratic is

    10T^2-8T-2 = 2(T-1)(5T+1) = 0.

As T>0, this forces T=1, t=1 and q=1. The original conic then has repeated core entries, and the two-chord formulas have the excluded denominator `1-t^3=0`. Hence this singular fiber contains no positive globally distinct nine-cube solution.

This closes only z=-1/3 in the selected family. It does not classify the other fibers or arbitrary additive cube grids.

## Stronger classification of all rational pairs

The same complete list also proves, without any sign restriction, that `(t^3+2)(10-q^3)=27` has exactly one rational pair. The map `r=tq` and quadratic identity require no division by either variable. At r=0, t=0 gives q^3=-7/2 and q=0 gives t^3=7/10; both values have 2-adic valuation -1 and cannot be rational cubes. At r=1, the quadratic gives t^3=1 or -1/5; the latter has 5-adic valuation -1. Therefore t=q=1, which directly satisfies the equation. See `../structure/independent-singular-review.md` for the independent audit. The conclusion still relies on the archived external genus-two classification, not on a Lean certificate.
