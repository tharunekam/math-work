# Characteristic-three Frobenius compression of three doubling bands

Ordinary refinement of f8fd30b437c3094dd01d473193a407dbb6446a01. Foreground W50 generation 3 remains protected; its latest state at 04:37 UTC has no competing doubling-orbit scope. Operations lease renewed through 06:08:15Z. No canonical submission.

**Result.** In characteristic three, a binary quadratic norm with a nonzero palette of three labels a,b,c admits at most eleven mutually nonzero-distance sites, improving the previous sixteen bound. If a+b+c=0, the bound improves to six. If eleven sites occur then -abc/(a+b+c) must be a square in the base residue field. In the zero-sum case six sites require -1 to be a square in that field. These statements hold even when the quadratic form is anisotropic.

Consequently a real configuration with exactly three doubling orbits all at the same 3-adic valuation has at most eleven sites; if the residue palette has zero sum it has at most six, and if the stated squareclass fails it has at most ten (hence two rare distances by the existing verified finite range). Every three-orbit configuration of n>=12 therefore has at least two valuation grades at every extended 3-adic place. The general bound n<=27 from the previous packet remains valid. When a grade of three orbits occurs in a larger spectrum, its cover factor improves from 16 to 11; it improves to 6 in the zero-sum case.

## Proof of the compressed ranks

Work first in a field containing factors x,y of the quadratic form, with squared norm xy. Put e1=a+b+c, e2=ab+ac+bc, e3=abc, and q=(x-u)(y-v). The annihilator polynomial is
P=q^3-e1*q^2+e2*q-e3.
Characteristic three gives q^3=(x^3-u^3)(y^3-v^3). The q^2 term has support on (x,y) exponents in {0,1,2}^2, and q^3 contributes exponents in {0,3}^2. The two highest products have fixed coefficients -e1,1, respectively. Thus every translate belongs to the span of the eleven functions
1,y,y^2,x,xy,xy^2,x^2,x^2y,y^3,x^3,x^3y^3-e1*x^2*y^2.
The evaluation diagonal is -e3 != 0, so the eleven functions bound cardinality. When e1=0 the six functions 1,x,y,x^3,y^3,x^3y^3+e2*xy suffice, giving the six bound.

## Determinant-square obstruction

For the eleven basis functions B in the displayed order, expand P(X-Y)=B(X)^T C B(Y). The coefficient matrix C is block diagonal after the same permutation of rows and columns. In zero-based basis indices the blocks are
- (0,4,10): [[-e3,e2,1],[e2,-e1,0],[1,0,0]], determinant e1;
- (1,3,5,7): [[0,-e2,0,-e1],[-e2,0,-e1,0],[0,-e1,0,0],[-e1,0,0,0]], determinant e1^4;
- (2,6): off-diagonal -e1, diagonal zero, determinant -e1^2;
- (8,9): off-diagonal -1, diagonal zero, determinant -1.
Thus det C=e1^7. For eleven vertices the square evaluation matrix E has E C E^T=(-e3) I, so (-e3)^11=(det E)^2 e1^7 and e1 is nonzero. Dividing gives
(-e3)/e1=(det E*e1^3/(-e3)^5)^2.
For the six-function basis with e1=0 the analogous matrix has three two-by-two blocks with off-diagonals 1, -e2 and -1 (the first block has top-left -e3). Its determinant is -e2^2. Saturation at six forces e2 nonzero and (-e3)^6=-(e2 det E)^2, hence -1 is a square.

These necessary squareclasses descend even when the norm is nonsplit. Over the base field of characteristic 3 any rank-two nonsplit binary form becomes a scalar times two conjugate linear factors over a separable quadratic extension. Divide by the scalar and scale the three palette labels accordingly. The Galois involution interchanges x and y. On the eleven basis functions it makes four transpositions (y/x, y^2/x^2, xy^2/x^2y, y^3/x^3), fixing all other functions, so det E is fixed. On the six basis functions it makes two transpositions, also fixing the determinant. Thus the square witnesses lie in the base field. Scaling labels changes (-e3)/e1 by a square, and does not affect -1. In rank one choose repeated linear factors after scalar normalization; duplicated columns preclude saturation. Rank zero is excluded by nonzero palette. This proves the stated square obstruction for every binary quadratic form, without a positivity assumption.

## Reproducibility and formal scope

The independent SymPy replay verifies both compressed polynomial identities exactly over the polynomial ring of characteristic three, the block decomposition, and all determinants above. Its SHA-256 is dfa70ea71a0a72dec7e01daa498608f1872a3033cdd59d89c16c39bec1a53c32. FrobeniusThreeOrbits.lean contains candidate ring expansion, the 11- and 6-dimensional split evaluation bounds, and the scalar consequence of the saturation determinant. The actual Galois descent, matrix determinant bridge, valuation quotient and full Euclidean transfer remain ordinary proof work, not verified Lean endpoints. New CI imports the previous diagonal evaluation source and checks the exact candidate declarations. No acceptance claim before its receipt.
