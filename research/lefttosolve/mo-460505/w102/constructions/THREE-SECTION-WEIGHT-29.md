# Every three-dimensional section has weight at most 29

Scope: regular elementary-abelian ternary translation witnesses at (2187,3,27), not unrestricted MO 460505. This final tightening uses THREE-SECTION-WEIGHT-30.md (4fc1ac6d2faae6bf77fa9f12fd3a94f4cb36f348) and its uniform exterior chart inequality C>=2(M-1). It gives fourth generalized Hamming weight at least 79.

**Theorem.** Every vector three-space R has W(R)<=29.

It remains to exclude W=30. Its internal cap has n=3 or 4. For a nonhost, as before let b be the number of dimension-two host intersections, d the number of disjoint hosts, and E the number containing no internal short. Here d=3(b+2) and b<=4. We strengthen the exceptional budget by one when b=4. Indeed four crossing lines cannot all be secants of the internal cap: for a triangle there are only three secants; for a quadrangle the six secants split into three pairs of opposite sides meeting at a nonshort, and selecting four necessarily takes an opposite pair, violating unique nonshort ownership. Thus at least one crossing line has footprint size at least three. In the exceptional budget count, its effective footprint (number of nonshort points minus one if it is itself exceptional) is at least three, rather than two. Consequently
    E <= d+13-n-2b-[b=4] = 19-n+b-[b=4] <= 22-n.
Here the expression 19-n+b-[b=4] uses d=3b+6; the last inequality follows from b<=4. In particular E<=19 for n=3, E<=18 for n=4.

If n=3, each positive exterior point has exceptional degree at least its weight, so 78=108-30 <=4E<=76, impossible. If n=4, the prior chart collision inequality gives 2(78-40)=76 <=4E<=72, also impossible.

Now suppose R is itself a vector host. It has exactly four internal short directions. The host R accounts for one of the d(s)=1+3w(s) hosts at each internal short s. Every other host containing an internal short contains precisely one, by the intersection-dimension bound. Thus exactly 3W=90 other hosts contain an internal short, and E=109-1-90=18 hosts are exceptional. Each exceptional host contains four exterior shorts.

The prior local collision proof C>=2(M-1) applies unchanged: every positive exterior point has degree 1+3w(t), its nonexceptional hosts consume disjoint internal labels, every nonshort difference in the chart belongs to a secant of the internal quadrangle, and a collision of two distinct hosts at an affine point on a line through an exterior and an internal short violates the cap property. No step of the chart proof assumes R is a nonhost. In the present host case, the possible two-label host through an exterior point is even absent, because distinct hosts cannot share a two-dimensional intersection. Hence summing the same inequality gives 76<=4E=72, impossible.

This excludes W=30 for hosts and nonhosts. Combined with the earlier result, every three-dimensional section has weight at most 29. No new computational hypothesis, Lean-kernel acceptance, or unrestricted root resolution is asserted. No constructive reservation is changed.
