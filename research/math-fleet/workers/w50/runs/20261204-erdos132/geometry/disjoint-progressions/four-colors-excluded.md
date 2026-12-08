# All four-color pairs of site-disjoint three-term progressions are impossible

Let a planar board of at least seventeen sites have at most eight distinct distances and no four collinear. Then any two site-disjoint three-term progressions on different lines determine at least five squared distances among their six pins. This is an ordinary proof with exact finite eliminations and stock Lean grid identities.

The complete low-color affine classification in four-colors.json leaves only eighteen oriented four-color frames, six up to reversal. The three staggered cases are excluded in staggered-four-color-exclusion.md. For the three remaining rectangles (h=0, H=1,3,4), the six pins in rational coordinates are (−2,0),(0,0),(2,0),(−2,1),(0,1),(2,1) with metric p²+S q², S=4H.

A site belongs to the finite bank if it has a base-color spoke or if it lies on two independent equal-spoke bisectors. The exact mutual-distance and no-four-collinear test in four-color-bank-caps.json bounds the number of bank sites by five, seven and four respectively. Every site outside this bank lies on one of the vertical lines p=−1,0,1 or the single horizontal line q=1/2, by the repeated-bisector enumeration. At most three board sites can lie on the horizontal line. Therefore a seventeen-site board must have an outside-bank site on a vertical line, since six pins plus seven bank sites plus three horizontal sites is only sixteen.

Reflection in p=0 identifies the two side lines. Fix a vertical observer (a,z) at a=0 or 1. Its four fresh squared spokes are
U+S z², V+S z², U+S(z−1)², V+S(z−1)²,
where {U,V}={0,4} or {1,9} for the center or side line. All four new values must be distinct, nonzero, and separate from the four base colors. Any further accidental equality of spokes would add an independent bisector since exactly two bisectors persist along the vertical line; any base equality would also place this observer in the bank. The entire palette L(z) of eight squared distances is now fixed.

Choose three noncollinear pin spokes for any exterior board site, with indices i,j,k in this palette, corresponding to pin coordinates (0,0),(2,0),(0,1). Its point coordinates are uniquely
p=(4+L_i−L_j)/4 and q=(S+L_i−L_k)/(2S).
These are quadratic polynomials in z with constant rational denominators. Its squared distance to the origin must equal L_i, and the squared distance to each of the remaining three pins must equal some element of the palette. The other two defining spokes then follow from the projection equations. rectangular-vertical.js enumerates all 512 triples, splits the finite label disjunctions, intersects their univariate polynomial conditions by exact gcd in Q[z], and discards roots of any forbidden color collision. Normalized squarefree supports are refined to pairwise coprime atoms, retaining also the triples valid for every z. A board of seventeen sites requires at least eleven distinct triples. Exactly eight atoms across all six vertical charts reach that threshold. They have degree one or irreducible degree two; the source explicitly checks the discriminants.

At those eight atoms, rectangular-terminal.js checks every possible mutual distance and collinear quadruple including pin sites by exact rational polynomial divisibility. The maximum allowed numbers of exterior sites are 1,1,4,4,4,4,4,4, all below eleven. The two rectangular center/side charts for H=4 and the center chart for H=3 already pass before the terminal. All cones of possible board realizations are therefore excluded. Combining the six exclusions proves the stated lower bound of five pin colors.

The transcript rectangular-vertical.json records the eight polynomials and maximum clique sizes, and DisjointTriples-receipt.json records the four native projection/Gram identities.
