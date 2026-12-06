# A primitive four-input family with fixed inputs 2, 3 and 8

For every positive integer n with (6n+1)(9n+4)=W² take the distinct primitive coefficients

    a=n,  b=3n+1,  c=24n²+12n+1.

They give four distinct positive integral inputs 2,3,8,H, where H=288n²+192n+26. In increasing input order the positive square roots of the products are

    3(2n+1)(4n+1), (6n+2)W, (8n+1)(8b+1),
    3(2n+1)(12n+1)(12n+3)(48n²+28n+3).

Each equality follows by multiplication. The four inputs are distinct for every n≥1, and gcd(n,3n+1)=1. Equivalently both 6n+1 and 9n+4 are individual squares. Their gcd divides 5, so their common squarefree part can only be 1 or 5. The latter would make 6n+1 equal to 5 times a square modulo 3, which is impossible.

## Complete parameter orbits

Z=36n+11 gives Z²−24W²=25. Write ε=5+√24 and choose W≥0. Multiplication by ε acts by (Z,W)↦(5Z+24W,Z+5W). Every solution with Z>0, W≥0 has a unique representative with 5≤Z+W√24<5ε by dividing by powers of ε. This fundamental interval has 5≤Z<25 and W≥0. Checking the integer pairs gives (5,0), (7,1) and (11,2). From each representative iterate forward. Modulo 36 the pairs return after twelve steps. For the three respective seeds the residues of the exponent j mod 12 with Z≡11 mod 36 are empty, {3,5,9,11}, and {0,2,6,8}. Omit the initial n=0. Thus the list is exhaustive and infinite. The first four parameters in increasing order are 28,160,15708,271788.

## How the family arises

Take a triple of the regular shape c=a+b+abR and a second positive constant input M≠R. Suppose a and b are nonconstant rational affine functions of one parameter with positive slopes and the product at M is a square identity. Order a,b by their eventual values. Write U=1+aM, V=1+bM and r=R/M. The third factor f=U+V−1+r(U−1)(V−1). If U,V have distinct roots, each linear root must divide f, since UVf is a polynomial square over the rationals up to its rational square leading constant. As r≠1 the values at U=0 and V=0 force respectively V=1 and U=1. Affinity would force V=1−U, against positive slopes. Therefore V=kU with rational k>1. The quadratic f must have zero discriminant, giving r=((k+1)/(k−1))², and its square root in kf is k((k+1)U−2)/(k−1). Applying the same argument at any additional positive constant input other than R,M would require the same proportionality with the coefficient of the parameter fixing k. Its constant term forces the input to equal M.

In the inverse-secant formulas of InverseSecants.md the two denominators are (g±2h)², where g=U+V+f−1 and h=kU((k+1)U−2)/(k−1). The numerators are of degree at most four in U. The leading term of g+2h is positive; the leading term of g−2h vanishes exactly when k=3, since the quadratic coefficients are rk and 2k(k+1)/(k−1). Thus an unbounded secant abscissa of this type requires k=3 and R=4M. Then b=3a+2/M, so positive integral coefficient specializations force M=1 or 2. Direct substitution gives the unbounded input M(36(aM)²+48aM+13). Taking M=2 gives the primitive pencil above. This uniqueness concerns the indicated secants and affine coefficients subject to a square identity.

## Finite computations

Run these commands in this directory with Node.js:

    node three-fixed-inputs.mjs 600 1048576
    node switched-full-kernel.mjs three-fixed-kernel-inputs.json 450

The first command checks all 400 primitive Pell models occurring through exponent 600 in the two nonempty orbits. It checks all 419,430,400 positive input/model pairs within the indicated range with local residue filtering and exact integer square roots, an additional 828,521 structured large candidates, and 12,483 signed group words up to overall sign, with 49,640 ordinary/torsion-translated coordinates evaluated on 73 models. The stored output describes the individual radii. The second command checks all squarefree covers and uses the continued-fraction projection in switched-full-kernel.mjs. On each of the four smallest models it recovers exactly 2,3,8,H through x=10^450. It considers 10,560 squarefree classes, retains 3,336 after congruences, and checks 694 projected candidates. All four supplied seed values are independently checked by exact products in the first command. These finite tests found no further input. They do not bound the number of positive inputs at arbitrary height.

ThreeFixedInputs.lean contains seven exact integer identities and controls. Its native workflow compiles and reimports the module, then checks the named theorems' axioms. This document makes no claim about an execution of the workflow.
