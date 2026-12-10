# Three-class square-band ledger (G23, 2026-12-10)

This extends square_band_ledger.md from the straddling two-degree case to all degree profiles in {D-1,D,D+1}. It builds on the prior centered adjacency argument and W103's Gram and rounded-cut work. Not a proof of the canonical root or a novelty claim.

**Theorem.** Let G be a finite simple C4-free graph on N=D²+r vertices, all degrees D-1,D,D+1, D a positive integer. Write H,C,M for vertices of degree D+1,D-1,D, with sizes h,l,m. Let delta=h-l. Let A be adjacency, L the hollow zero-codegree leave, x=g-D1, y=Ax-(1-x), R=sum y_i², and e_ST the number of leave edges between disjoint classes S,T, e_SS the number internal to S (unordered). Then

    R+4e_HM+2e_MM+8e_HH
      = delta²+(r-2D)delta+2hr-3h+l+m(D+r).     (1)
    sum y = (D+1)delta-m.                     (2)

At N=D², D>=2, average degree >=D (delta>=0), these imply m>=D. If average degree is strictly greater than D, m>D. If m=D, the average is exactly D; h=l=(D²-D)/2; y_i in {-1,0} with exactly D negative entries; e_HM=e_MM=e_HH=0. Hence every H vertex has leave degree 0 or 1 and all its leave neighbors are in C, every M vertex has leave degree D-2 or D-1 and all its leave neighbors are in C, and every C vertex has leave degree 2D-4 or 2D-3. The D=2 boundary is attained by a triangle with one pendant vertex. No claim that equality is attainable for larger D.

**Proof.** The hollow Gram identity A²=J+diag(g-1)-L yields Ax=(D-1)(1-x)+r1-ell, where ell=L1. Put a=sum_H Ax,b=sum_C Ax,c=sum_M Ax. Then

    a+b+c=D delta+h+l,
    hr-a=2e_HH+e_HC+e_HM,
    l(2D-2+r)-b=2e_CC+e_HC+e_CM,
    m(D-1+r)-c=2e_MM+e_HM+e_CM.

Set U=||Ax||². Since x takes values 1,-1,0,

    U=delta²+Dh+(D-2)l+2e_HC-2e_HH-2e_CC,
    R=U-4b-2c+4l+m.

Substitute the class ledgers in the two norm equations, cancel e_HC,e_CC,e_CM, and use a+b+c. This gives (1). Equation (2) follows by subtracting the sum of 1-x from sum Ax.

At r=0, let Q=4e_HM+2e_MM+8e_HH>=0. Since h+l+m=D², (1) becomes

    R+Q=delta²-(2D+2)delta-D²+m(D+1).

Cauchy and (2) give D² R>=((D+1)delta-m)². Combining and expanding gives the strengthened centered restriction

    D²[m(D+1)-D²]
      >= 2(D+1)delta(D²-m)+(2D+1)delta²+m².     (3)

If delta>=1 and m<=D, the left side is at most D³, whereas the first term on the right is at least 2(D+1)(D²-D)=2D³-2D>D³ for D>=2. Thus m>D. If delta=0, integrality of y gives y_i²>=-y_i, so R>=m by (2). Hence D(m-D)=R-m+Q>=0. Equality forces R=m,Q=0, and every integer y_i satisfies y_i²+y_i=0. The exact leave-degree assertions follow from Ax=(D-1)(1-x)-ell and y=Ax-(1-x). This proves all assertions.

For each fixed nonnegative H2 offset c, take D arbitrarily large such that k=D-c-1 is positive even. N=D² lies in [(k+c+1)²,(k+c+3)²). The result rules out actual witnesses whose degrees are D-1,D,D+1, whose mean is at least D, and whose middle class has fewer than D vertices (or at most D if mean>D). This is not universal forbidden-order nonexistence: regular D graphs, many middle vertices, mean below D, and broader degree profiles are not excluded. It is a constraint independent of a prescribed leave.

An exact integer audit checked 199 genuine C4-free graphs, 164 eligible profiles (56 with all three classes, 117 positive leave penalties, 52 positive degree surplus), and 6,462,124 hypothetical handshake-compatible small-middle square histograms through D=100. All passed, repeated byte-identically; the D=2 equality control was observed. Only one actual square/high-average control was present; the large-order conclusion relies on the proof, not exhaustive graph enumeration. See the local audit files and pending strict Lean scalar checker (graph extraction not formalized).