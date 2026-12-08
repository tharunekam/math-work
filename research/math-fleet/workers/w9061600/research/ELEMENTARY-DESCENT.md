# An elementary descent for the Mordell equation at 82

Assume x²=y³+82 in natural numbers. Work in ℤ[t]/(t²−82) with α=x+t. On the lattice with basis y, α define

    f(u,v)=N(yu+αv)/y = yu²+2xuv+y²v².

The determinant of its symmetric matrix is −82. Among unimodular bases choose a first vector w minimizing the positive absolute value of its represented coefficient A. Denote the second vector by z and complete the square by replacing z with z−qw to center the middle coefficient b. If |A|≥10, then C=(b²−82)/A is nonzero and has smaller absolute value than |A|. Thus 1≤|A|≤9 and 2|b|≤|A|. Orientation can be chosen positive.

In this basis Nw=yA and conjugate(w) z = y(b+t). The cube of *every* lattice vector divided by α has integral coefficients: y³/α=x−t, y²α/α=y², yα²/α=yα, and α³/α=α². Put E=w³/α and T=z³/α. The preceding identities imply N(E)=A³ and E(b+t)³=A³T. They are polynomial identities and can also be checked by expansion using x²=y³+82. Only the third power is needed.

Write E=h+kt. Multiplication by either 9+t or 9−t changes the sign of the norm and preserves divisibility of both coefficients of E(b+t)³ by A³. If |k|≥7, the inequality |h²−82k²|=|A|³≤729 forces 8|k|<|h|<10|k|. One sign gives |9k±h|<|k|. Integer descent reaches |k|≤6, hence |h|≤61. Exactly sixteen pairs (A,b) have 1≤|A|≤9, 2|b|≤|A| and A|(b²−82). The only pairs which admit these norm and cubic-divisibility data have A=±1. Finite arithmetic and a reproducible table are in this directory.

Return to the original, unscaled E=w³/α. Its norm is now ±1. Reducing a norm ±1 unit by the same height argument shows that the units are ±(9+t)^n for integer n. Absorb cubes and signs into the cubic factor. Hence α is a cube times 1, 9+t, or (9+t)⁻¹=−9+t. Comparing t coefficients rules out the unit-free case and gives u³+3uv²−18v³=1 in each remaining case. The cubic order and two independent certificates for its norm-one units force (u,v)=(1,0); substitution yields x²=81, contrary to x²=y³+82.

This elementary route replaces ideal classes and the Minkowski bound entirely. The matrix reduction, quadratic unit reduction, cubic norm-one unit classification and the combined theorem still require a successful Lean kernel check. The arithmetic table is an independent computation.
