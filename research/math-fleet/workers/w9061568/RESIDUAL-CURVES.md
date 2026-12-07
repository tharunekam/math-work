# Residual curves in a fully covered rectangle

Suppose an arrangement has s rows and three disjoint classes of m carriers each, for m≥2. On each row the three classes give the same m distinct marks, each used exactly once by each class. Assume all sm marks are distinct and the total multiplicity cap is four. This is the complete reuse situation constructed in [CUBE-ROWS.md](CUBE-ROWS.md). It is stronger than merely having two secondary lines at every point of [the extracted array](DENSE-RECTANGLES.md).

## Product identities and the residual degree

Choose homogeneous linear equations for the rows, and let R denote their product. Let A,B,C be products of the line equations in the three carrier classes. On any one row, the degree-m binary forms A and C have the same m simple roots and are proportional. The same is true of B and C. For two different rows their mutual intersection lies on no carrier, since a carrier there would make two marks coincide. Evaluating at that intersection identifies the two rows' proportionality constants. Hence we may multiply A and B by nonzero global scalars such that every row divides A−C and B−C. Distinct linear factors are relatively prime, so

    A−C = R U,       B−C = R V,       A−B = R(U−V).

None of these differences vanishes identically because the carrier line sets are disjoint. In particular s≤m and U,V,U−V are nonzero homogeneous forms of degree d=m−s. Every A/C intersection outside the rows lies on U=0, every B/C intersection outside the rows lies on V=0, and every A/B intersection outside the rows lies on U−V=0.

If s=m, the m² distinct marks exhaust all m² cross-class line pairs for each pair of classes. The rows and the three carrier classes form a projective 4-net of order m. In characteristic zero an embedded 4-net requires −3 to be a square in the ground field. The real plane therefore requires s≤m−1. See Korchmáros, Nagy and Pace, [Theorem 4.2](https://arxiv.org/pdf/1306.5779#page=7).

## Local ordering at the marked points

At a mark P, precisely one linear factor of each of R,A,B,C vanishes. The differentials of the products there are nonzero covectors representing the four distinct lines in the pencil through P. Work in any affine trivialization near P. The covectors dR and dC form a basis and the identities give

    dA = dC + U(P) dR,       dB = dC + V(P) dR.

It follows that U(P),V(P),U(P)−V(P) are all nonzero. In the projective line of covectors, the row has coordinate infinity and the C, A, B carriers have coordinates 0,U(P),V(P). The carrier opposite the row in the cyclic order is the middle of these last three numbers. A simultaneous reversal of signs leaves the middle class unchanged, so this description also works across homogeneous chart changes.

On any one of the original rows or carriers none of U,V,U−V restricts identically to zero because that line has a marked point. Their restrictions therefore have at most 3d distinct projective zeros altogether. The opposite-carrier class is constant at all marks in each connected component of the line minus those zeros. For d>0 the cyclic order of marks on each row or carrier accordingly runs through at most 3d constant blocks, ignoring empty components and merging adjoining blocks of equal class. The conclusion tracks which of the three labeled carrier classes is opposite the row; it does not order the other two.

## When one row is missing

If s=m−1, U,V,U−V are real lines. None coincides with an original row or carrier because all three are nonzero at every mark. Each C carrier meets all but one of the m A carriers on the rows; its unique remaining A intersection lies on U. The same count on each A carrier shows the m remaining A/C pairs occur at distinct points. Their common line U completes the rows to a 3-net for the two classes A,C. In the same way V completes B,C, and U−V completes A,B.

If U and V were proportional, all three residual lines would coincide. Every C carrier would then meet its remaining A and B partners at the same point of that line, completing the four original classes to a real 4-net, which is impossible. Hence U,V,U−V are three distinct concurrent lines. Their common point T lies off all the marks. At a mark the opposite-carrier class is determined by the location of [U(P):V(P)] among the three intervals in the real projective line cut by zero, one and infinity. In particular it is constant at marks on the same line through T.

Applying these identities to a positive-density array requires three fixed carrier classes covering every mark on every selected row. The common-neighbor extraction alone supplies only two individual secondary lines per mark. The rational cube construction already meets this requirement on logarithmically many rows.
