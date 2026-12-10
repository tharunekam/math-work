# Odd-degree strengthening of the three-class square ledger

G23, 2026-12-10. Uses three_class_ledger.md and the previously established odd-neighborhood matching argument (not a new discovery). The new step is to keep its effect on the centered integer residual sum.

**Theorem.** In the notation of three_class_ledger.md, suppose N=D², D>=4 is even, delta=h-l>=0. Then

    m(D+3) >= 2D²+(3D+4)delta-delta².              (4)

If m<=2D, the centered Cauchy restriction (3) of that note forces delta<=D, and hence

    m(D+3) >= 2D²+(2D+4)delta.                     (5)

In all cases, m>=ceil(2D²/(D+3))=ceil(2D-6+18/(D+3)). In particular the m=D equality of the previous theorem is impossible for even D>=4. If m<=2D the total surplus delta is bounded above by (m(D+3)-2D²)/(2D+4); in particular delta<3 when m<=2D, since at m=2D this bound is 6D/(2D+4)<3. Thus delta<=2. Handshake at even D forces delta even, so delta=0 or 2. But delta=2 is itself impossible: (4) would imply m(D+3)>=2D²+6D+4, whereas m<=2D gives m(D+3)<=2D²+6D. Consequently **delta=0 whenever m<=2D**. Then m is even, and for all even D>=16 with m<=2D the only possibilities are m=2D-4,2D-2,2D.

**Proof.** Since G is C4-free, the graph induced by the original neighbors of any vertex has maximum degree one. If a vertex has odd original degree, its neighborhood contains an unmatched vertex, forming a zero-codegree pair with it. Thus every high vertex (degree D+1 odd) has leave degree >=1. At r=0 the exact row identity gives y_i=-ell_i<=-1 on H. For every integer y we have y²>=y; for y<=-1 we have y²>=y+2. Summing with the high-class improvement yields R>=sum y+2h=(D+1)delta-m+2h. The ledger at r=0 gives R+Q=delta²-(2D+2)delta-D²+m(D+1), with Q>=0. Substitute 2h=D²-m+delta to obtain (4).

If m<=2D and D>=4, then D²-m>=D²/2. The Cauchy ledger has left side D²[m(D+1)-D²] <= D²(D²+2D), while its first right-hand term is >=D²(D+1)delta and the others are nonnegative. Cancel D²>0 to get delta <= (D²+2D)/(D+1) < D+1, so delta<=D. Consequently (3D+4)delta-delta² >=(2D+4)delta, proving (5). If m>2D the claimed uniform m bound is automatic. The sharper inequality (4) eliminates delta=2 after (5) bounds delta, as shown above. No limit argument is used.

This is a necessary condition for actual simple C4-free graphs. For every fixed odd H2 offset c, take arbitrarily large even D with k=D-c-1 positive even, N=D². The strengthened condition applies to degree profiles inside {D-1,D,D+1} with mean at least D and the required minimum degree. At even offsets the preceding all-D result still applies. It does not rule out all graphs, and the root remains open.

Audit: 194 genuine C4-free graphs, 580 odd-degree vertices, 73 even-centered profiles, 87 high residual checks. The single square high-average positive control is D=2 (excluded from the D>=4 strengthened theorem). Scanned 10,573,619 small-middle handshake-compatible scalar profiles for even D up to 500; 1,344,951 passing the baseline scalar tests fail (4); 746 pass both arithmetic tests (not necessarily realizable). Exact audit repeated byte-identically. The scan is limited to m<=2D, delta<=D+1, justified by the Cauchy bound; no large graph enumeration or external novelty claim. Six scalar Lean auxiliaries dispatched separately.
