# Eight consecutive circular powers, arbitrary rotation step

For a set of at least seventeen planar sites with at most eight positive distances, eight consecutive powers of any unit complex number on a circle force the entire set onto the circle and its center. This extends the regular-host result beyond its upper host order of eighteen and includes irrational rotations.

Let the pins be 1,u,...,u⁷ after transforming the circle to the unit circle. If the order of u is at most fourteen, the eight-regular-host theorem applies. Otherwise all seven squares O_j=2−u^j−u^(−j), 1≤j≤7, occur and are distinct. An additional site may use at most one fresh spoke length. Assume there is an off-circle, noncentral site.

If two spokes coincide, write u=z². The site has form t z^k with real nonzero t; reflecting the progression reduces k to 1,...,7. Its distinct projections are Tr(z^|2i−k|), 0≤i≤7. Distinct absolute powers give distinct traces since the order of z² exceeds fourteen. At most one projection yields a fresh length, so choose two old spokes among the first three different projections and test all ordered pairs of distinct old labels. Subtract those two matches to determine t, then use exact univariate polynomial gcds to test every remaining required match. Remove polynomial factors coming from step order ≤14, vanishing denominators or actual endpoint hosts. Every allowed factor is cyclotomic of order 15,17,30,32,34 or 36 for z. Thus u has order 15,16,17 or 18, all handled by the regular-host theorem.

If all eight spokes are distinct, exactly seven are old. At least three of the first four pins have distinct old spokes. In this check write z=u and work with the two formal point coordinates X,Y, conjugates at a true Euclidean site. Put S=z⁷, A_i=S z^i, B_i=S z^(−i), and write the old squares multiplied by S as polynomials O_l. For an anchor triple a,b,c with labels l,s,t, the two linear equations are

    (B_b−B_a)X+(A_b−A_a)Y = O_l−O_s,
    (B_c−B_a)X+(A_c−A_a)Y = O_l−O_t.

The determinant D is nonzero for distinct pins (the points on XY=1 are noncollinear in triples). Cramer's rule determines X=N_X/D,Y=N_Y/D. Each additional old-label match is consequently the polynomial equality

    S(D²+N_X N_Y) − D(N_X B_i + N_Y A_i) − O_v D² = 0.

There are four possible anchor triples and 7·6·5=210 assignments per triple. Among the other five pins one is omitted; the four remaining pins must use the four as-yet unseen old labels in some order. Intersect the corresponding polynomial zero sets exactly. Discard roots on the original circle (N_X N_Y=D²), reflection axes (N_X=z^k N_Y for one of k=1,...,13), or the original hosts. An identically vanishing candidate family on the original circle is intentionally retained as a valid case of the theorem rather than miscounted as a contradiction. The calculation leaves no possible off-circle, nonaxis root.

This proves the result with the regular-host theorem. The library-free JavaScript verifier uses arbitrary-precision integer arithmetic and exact polynomial gcds. Execute `node verify_eight_progression.js`. Full Lean translation remains pending.
