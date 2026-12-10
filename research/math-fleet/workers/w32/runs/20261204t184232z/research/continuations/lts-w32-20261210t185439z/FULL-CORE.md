# Exact generic full core palette for shared-bisector groups

This strengthens the local obstruction to the complete core, including all cross-group pairs. Fix the finite initial prime list, s and scalar lists before taking T large. Write C=U_h conjugate(U_g)=R+i I, N(C)=Q^2. Let x=L_{h,j}, y=L_{g,k}, sigma=±1 denote the target sign. Direct expansion gives the squared label divided by q:

    P(T) = 2(Q-R)q^3 + 2I q^2(y-x)
         + q[Q(x^2+y^2)-2Rxy-4Iy] + 4Rxy
         + 4 sigma T[(Q-R)q y - Ixy],
    q=1+T^2.

This is an integer polynomial in T of degree at most six. Multiplying by q restores the actual squared norm. For same-group pairs R=Q,I=0 and P=Q[(x+y)^2+T^2(x-y)^2], so formal equality is exactly the previously classified unordered-pair joint-sign equivalence. Cross-group pairs have R<Q and degree six. They cannot collide formally with any same-group pair.

Take all scalar lists positive (choose positive CRT lifts), with each group in its own residue class mod Q. For a cross-group formal polynomial, its leading coefficient determines R and its T^3 coefficient determines sigma*y. Positivity determines sigma and y, and y mod Q determines g. The T^4 coefficient then determines I(y-x). Since R^2+I^2=Q^2, the only options for C are C or conjugate(C). For g fixed the latter would give U_{h'}=U_g^2 conjugate(U_h)/Q. At any prime where h and g differ, the selected-factor valuation of U_{h'} would be 2 or -1, impossible for a binary word; this follows directly from the selected-factor valuations of U_g^2/U_h. Thus C, h and I are fixed (I!=0 because otherwise U_h=±U_g, inconsistent with distinct words). Then the T^4 coefficient also fixes x. Every cross-group polynomial is distinct.

For the sign-paired lists, every negative y can be mapped to positive y by simultaneous reflection of both endpoints (complementing h,g, negating x,y and changing sigma). The coordinates are transformed by z -> -conjugate(z), preserving all distances. Thus each cross-group formal class consists of exactly two edges, by the preceding positive-y argument (x need not be positive in that argument). No other formal collisions.

There are n0^2-4ms^2 cross-group edges, and each same group contributes (3s^2+s)/2 actual formal local classes, disjoint between positive groups; paired groups share exactly their local classes. Consequently the exact generic CORE palette is

    K_core = n0^2 - m(5s^2-s)/2                   (positive lists),
    K_core = [n0^2 - m(5s^2-s)/2]/2               (sign-paired lists).

There are finitely many distinct polynomials for each fixed finite list, and every nonzero difference polynomial has finitely many roots. For all sufficiently large T satisfying the earlier divisibility constraints, evaluation cannot produce additional collisions. The corner augmentation can only increase the palette, so this entire sufficiently-large-T family remains quadratic in n0 as m grows, regardless of s. This is an exact theorem about actual norms, not a genericity assertion for arbitrary q; special T roots or changing the scalar lists simultaneously with T are not excluded by the polynomial argument. The strengthened stepped local obstruction covers many such choices independently.

polynomial-replay.js evaluates every coefficient tuple and compares q*P(T) with the coordinate distance from both saved finite experiment files, including all cross groups. It checks the formula for the number of formal classes and separately the actual core palette. Finite experiments also have 2n0+1 additional corner labels, but no asymptotic formula for that category is asserted. This is a separate exact implementation by the same worker, not an external reviewer.
