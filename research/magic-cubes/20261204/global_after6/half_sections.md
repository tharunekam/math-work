# Paired halves on the two opposite elliptic curves

The two six-root families are defined by the signed multiples $(−8,1,2)$ and $(9,1,−3)$ of the generator $(u,−1)$ on the Fermat cubic of gap (u^3-1). On each of the two gaps from the marked row to the remaining rows, denote the existing columns by (P,Q). A point with lower root (v) and gap (d) has ordinate (w=1+2v^3/d). On this ordinate, doubling is the universal rational map
$$
D_2(w)=(w^4+18w^2-27)/(8w^3).
$$
The new lower root on the two opposite curves must coincide. Thus if its points on both curves are halves of chosen points (A_i), the same rational (T=v^3) satisfies (D_2(1+2T/d_i)=w(A_i)) for both (i).

Take (A_i) independently from (P,Q,P+Q,P-Q,-P+Q,-P-Q). For each family the 36 resultant equations in (u) are all nonzero. After removing only factors at which some of the six original coordinates vanishes, has a pole or coincides with another, the remaining squarefree polynomials have no rational roots. This eliminates all 72 pairs on all nondegenerate rational parameters. No restriction on the height or size of the new axis is used. Both halves must have parents in the displayed six-element sets.

The input file uses (y) for (u) and (x) for (T). It forms primitive quartics before taking the resultant. If dividing by polynomial content appears to lose a specialized root, a specialization with a genuinely finite parent and nonzero finite gap still satisfies the primitive equation by the morphism on the projective ordinate. More concretely write (d=a/b, w(A)=h/g) in lowest terms. Away from (ab=0), a primitive quartic can have nonconstant content at (u_0) only if (h(u_0)=g(u_0)=0), since its leading coefficient is (16gb^4) and the parent contribution has nonzero cubic coefficient if (g=0, h\ne0). Coprimality excludes this case. A pole of the parent ordinate is allowed projectively by the same cleared equation.

The previously archived direct-section computation also excluded all 64 pairs from each model formed by independently choosing from the set of all signed sums and signed doubles on the two opposite curves. The direct computation equates the two lower roots and has no nondegenerate rational parameter. These two tests leave infinitely many section choices and point pairs open.

From the global2 directory run

    LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 768M half_opposite.gp > half_opposite.log
    LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 768M fourth_sections.gp > fourth_sections.log
