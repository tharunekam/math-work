# The tangent class at a good prime

For a smooth fixed-difference cubic (C:2j^3+z^3+Aj-z-N=0) in characteristic (p > 3), write (H) for its hyperplane class. A rational point (P) prescribes the class (H-3P) modulo (3\operatorname{Pic}^0(C)). Changing (P) only adds a triple. This gives a necessary local condition for an integral or rational point on the original plane. In a two-dimensional 3-quotient, identifying the class up to isomorphism can narrow the eight nonzero residue classes to two when the only curve automorphisms are the two signs.

Choose a finite point ((j_0,z_0)) admitting a finite tangent slope (t_0=-(6j_0^2+A)/(3z_0^2-1)), and require (q=6j_0+3z_0t_0^2\ne0). Write a secant as (z=z_0+t(j-j_0)) with (h=j-j_0). After removing its forced root (h=0), its equation is (a_0 h^2+b_0h+c_0=0), with (a_0=2+t^3, b_0=6j_0+3z_0t^2, c_0=6j_0^2+A+(3z_0^2-1)t). In coordinates (u=t-t_0, y=2a_0h+b_0), this gives (y^2=a u^4+b u^3+c u^2+d u+q^2). The two points above (u=0) are the chosen origin (P=(0,q)) and its tangent residual (Q=(0,-q)), including by continuity on the smooth projective model. Thus (Q-P=H-3P).

The map to a Weierstrass cubic is
[
 X=(2q(y+q)+du)/u^2,quad
 W=((X^2-4q^2 a)u-dX-2q^2 b)/(2q).
]
Expanding the quartic yields
[
 W^2=X^3+cX^2+(db-4q^2 a)X+(q^2 b^2+ad^2-4q^2ac).
]
The origin becomes infinity. At (Q) the coordinates are (X=d^2/(4q^2)-c, W=(-dX-2q^2b)/(2q)). In odd characteristic greater than 3, two isomorphic short Weierstrass models differ by a scaling ((x,y)\mapsto (v^2x,v^3y)); enumerate **all** compatible scalings. For a globally proposed class (T), retain it precisely when (T-\iota(Q)) lies in the image of tripling for at least one such isomorphism. If the optional affine origin chart is unavailable the code retains the flex-only condition. Rank-open inputs return without a global exclusion.

Run `node research/fixed-difference/class-audit.mjs` for an independent finite-field test. It reconstructs 1,258 smooth curves for (n=8782, 0\le r\le40, p\le137), compares the triple test against the direct plane Hessian including infinity in all of them, and checks the class using two different choices of origin for all 35 nonzero classes with a two-dimensional 3-quotient. Output is `{"checked":1258,"twoDimensional":35}`.

The enhanced PARI entry point is `w77DiffSieve(n,r,pmax,effort,1)` after reading `search/fibers.gp` and `research/fixed-difference/three-sieve.gp`. The optional last argument defaults to zero to preserve the flex-only search. A report of zero surviving classes requires a full-rank, 3-saturated generating set, checks only at good primes, and is an exclusion of that fixed-difference genus-one fiber. Positive survivor counts alone do not supply rational or integral points.
