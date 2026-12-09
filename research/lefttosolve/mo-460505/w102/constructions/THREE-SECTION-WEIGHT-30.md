# Every three-dimensional section has weight at most 30

Scope: regular elementary-abelian ternary translation witnesses at (2187,3,27), not unrestricted MO 460505. This strengthens THREE-SECTION-WEIGHT-31.md (cebf41182c00555f27536e7d09a397b673493baa), using the same exceptional-host incidence budget and internal-quadrangle collision rule. It does not require any upper bound on the exterior weight of an individual chart.

**Theorem.** Every vector three-space R has W(R)<=30. The associated rank-seven ternary length-108 code has fourth generalized Hamming weight at least 78. This includes both hosts and nonhosts.

For a host the earlier HOST-SECTION-PACKING.md already gives the conclusion. For a nonhost with W>30, there are n=3 or 4 internal short directions (each weight <=12). The earlier counting proof gives b<=4 and
    E <= 13-n+b-3(W-32) <= 113-n-3W,
where b counts dimension-two host intersections with R, and E counts all hosts containing no internal short, including those disjoint from R. The total exceptional incidence cost among exterior positive shorts is at most 4E.

For n=3, each positive exterior short t uses at most three nonexceptional hosts, so e(t)>=3w(t)-2>=w(t). Therefore 108-W<=4(110-3W), giving 11W<=332 and W<=30 integrally. (This argument in fact holds for every nonhost with n=3.)

For n=4, retain the forty affine exterior charts and internal quadrangle of the preceding theorem. We strengthen the chart cost to
    C = sum e(t) >= 2(M-1),
where M=sum w(t) in that chart.

## Stronger collision costs

Recall the collision rule: whenever two exterior shorts t,u use distinct endpoints of a secant covering their nonshort difference direction, their two corresponding hosts must coincide. Otherwise the affine line intersections give a shared short on a line with t and an internal short, violating the cap property. A coinciding host must use both internal labels.

Call a point *fully separated* if it uses all four internal labels in four distinct nonexceptional hosts, one label per host. This includes a weight-one saturated point with e=0 and a weight-two point with e=3 (degree seven, four nonexceptional hosts). A fully separated point cannot coexist in its chart with any other positive point using at least three internal labels. Indeed choose a secant covering the difference and orient it so that the other point uses its endpoint; the fully separated point uses the other. The required common two-label host is impossible at the fully separated point.

If a saturated weight-one point occurs, then all other positive points in that chart use at most two internal labels. In particular they have at most two nonexceptional hosts, so e(t)>=3w(t)-1>=2w(t). Hence C>=2(M-1).

Otherwise, for each positive point e(t)>=1+3w(t)-4=3w(t)-3. For weight one we also have e(t)>=1, since there is no saturated point. The only ways for e(t) to be strictly below 2w(t) are:
* weight one, e=1, a deficit of one;
* weight two, e=3, also a deficit of one.
For w>=3 the bound 3w-3>=2w is sufficient.

The prior exact quadrangle argument proves that at most two weight-one points with e=1 can coexist in a chart. If a weight-two point with e=3 occurs, it is fully separated and hence cannot coexist with another such point or with a weight-one point with e=1 (the latter uses at least three labels). So the total deficit below 2M is at most two in every chart without a saturated point as well. This proves C>=2(M-1) uniformly, including empty charts.

## Global consequence

Summing over the forty charts, whose weights sum to 108-W, gives
    136-2W = 2(108-W-40) <= sum C <= 4E <= 4(109-3W).
Rearrangement yields 10W<=300, i.e. W<=30. This contradiction rules out every W>30, independent of the unresolved W=37 solid configuration. The fourth generalized Hamming weight is at least 108-30=78.

The proof is a mathematical consequence of the published collision rule and quadrangle classification; it uses no new computational assumption. No Lean-kernel acceptance, unrestricted root resolution, or constructive reservation change is claimed.
