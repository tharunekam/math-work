# Exact observer palettes using only integer checks

For the third valuation level, a diamond child observed by six sites at three common squared distances forces those squared distances to be 1/3, 4/3, 7/3 in units of the short side squared. A triangle child observed by four sites at two common squared distances forces the triangle to be short equilateral and the two squared distances to be 1/3, 4/3 or 1/3, 7/3. Here the cross lengths are positive, shorter than the diameter, and distinct from the short internal length. The following argument replaces quadratic-field root enumeration in the observer step of all-rational-metrics.md.

## Six observers of a diamond

Write the three squared distances as r, r+B, r+C in increasing order. A site (x,y) in the orthogonal diamond frame sees the long tips at squared distances x²+y²+3/4±√3x and the short tips at x²+y²+1/4±y. Choose the unordered pair of labels for the long tips and the unordered pair for the short tips. If v=(0,B,C), the difference of their sums gives v_i+v_j−v_k−v_l=1, a row aB+bC=1. A profile accounts for at most (1 or 2) times (1 or 2) sites by reflections in the coordinate axes. The common lowest squared distance equals

    (v_j−v_i)²/12 + (v_l−v_k)²/4 + 3/4 − (v_i+v_j)/2.

If two realized rows are linearly independent, write them as (a,b),(a′,b′) and set d=|ab′−a′b|. Subtraction gives dB=±(b′−b), dC=±(a−a′). All row entries have absolute value at most two, so d≤8 and the positive numerator pair u=dB, w=dC satisfies 1≤u<w≤4. There are just 48 triples (d,u,w). For each profile one computes 12d²r as an integer. Group by this integer and add the reflection weights. Of 49 individual profiles surviving the physical inequalities over these 48 cells, exactly two cells admit a total weight at least six. They are two representations of (r,B,C)=(1/3,1,2), with capacity ten.

If all realized rows are parallel, their common right-hand side forces identical coefficient vectors. Summing the weights of all formal profiles for each nonzero row shows only (±1,0),(0,±1),±(1,−1) can reach six. With 0<B<C this says that a *fixed* lower label t and upper label t+1 differ by one. Recovering the three label counts from the two coefficients uses that the sum of the counts is zero. Thus every profile in this row takes the form long {c,t+1}, short {c,t}; cancel their common entry c. Squaring the two half differences in the coordinate formula and equating the long mean to (c+t+1)/2 gives 3t=(c−t−1)². Each choice of c produces at most four sites. Since t>0, c=t+1 cannot occur. With at least six sites the remaining two choices must both occur, one of them c=t. Hence t=1/3; the other, distinct solution is c=t+2. The palette is again {1/3,4/3,7/3}.

## Four observers of a triangle

Choose the apex of the isosceles triangle as origin. Its two basis sides have common squared length R, with opposite squared length T; the three cases (R,T) are (1,1),(1,3),(3,1). Write the common radii as l,l+h in squared units (h>0) and the three label bits as i,j,k. The twice-Gram matrix H has diagonal 2R and off-diagonal 2R−T, with positive determinant z=T(4R−T). If (x,y) are the observer's coordinates in this basis, H(x,y)=(R+h(i−j), R+h(i−k)). Each bit triple therefore identifies at most one observer.

Writing a=i−j, b=i−k gives

    z l = T R² + Lh + Qh²,
    L = TR(a+b)−zi,     Q = R(a²+b²)−(2R−T)ab.

No four bit triples yield identical (L,Q) in any of the three shapes. Thus four observers force a nonidentical pair with h=(L′−L)/(Q−Q′). Testing its positive values gives just the two short-equilateral palettes. Both have exactly four matching bit profiles. The largest identical-polynomial families have sizes 3, 2 and 2 in the indicated shape order.

## Reproduction and formal status

Run `node observer-grids.mjs` and compare its complete standard output with `observer-grids.json`. The two Lean modules supply independent closed computations, Cramer's two identities, the replacement formula for parallel rows, and the Gram determinant identities. Their workflow records the exact compiler, source commit, axiom reports and exit codes. A result for the stock compiler requires a successful run. Individual module results do not certify the entire two-rare-distance theorem.
