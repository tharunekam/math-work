# Two conics over odd prime fields

The pair identity and global Melchior inequality also hold for a field-linear family in arbitrarily large characteristic with positive limiting four-line density. For an odd prime p take the union in the affine plane over F_p of the graphs y=x² and y=x²+1. Write e for the quadratic character of −1. Then n=2p, no line contains more than four points, and the exact counts are

    t₂ = p(p+1)/2,   t₃ = p(3+e)/2,   t₄ = p(p−4−e)/4.

In particular t₄/n²→1/16. Every set is covered by two conics. Real incidence or characteristic-zero hypotheses in the curve argument cannot be replaced by a statement uniform in all prime fields of arbitrarily large characteristic and with n of order p. This gives no real counterexample.

## Count

There are p vertical lines with two points each. A nonvertical line of slope a and intercept b meets the two graphs in the roots of two quadratics of discriminants u=a²+4b and u−4. For each fixed a, u runs through the field exactly once. Each quadratic has 1+χ(discriminant) roots, where χ(0)=0. The roots on the two graphs correspond to different points.

The character sum ∑_u χ(u(u−4)) is −1. Indeed, the equation z²=u(u−4) is equivalent to (u−2−z)(u−2+z)=4, which has p−1 solutions (one for each nonzero first factor); counting z at each u gives p plus the character sum.

For u other than 0,4, a four-point line is equivalent to both characters being +1. Summing (1+χ(u))(1+χ(u−4))/4 on this domain gives (p−4−e)/4: the four numerators contribute p−2, −1, −e, and −1. Exactly two intersections in this domain means the two characters are opposite; there are (p−1)/2 choices of u. At u=4 there are three intersections. At u=0 there are three when e=1 and one when e=−1. Thus the three-point count per slope is (3+e)/2. Summing and restoring the vertical lines gives the formulas.

They satisfy t₂+3t₃+6t₄=binom(2p,2) and t₂−t₄=p(p+6+e)/4≥3. The latter is the particular global numerical constraint in the real target. It is an arithmetic property of these examples. No hereditary inequality or real representability is assumed here.
