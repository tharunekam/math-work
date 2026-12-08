# Integer-convex wedge budget refinement

In the complementary-chord budget B(D,P) from split-wedge.md, for integer degree d and integer tangent t,

2 choose(d,2) - [2td-t(t+1)] = (d-t)(d-t-1) >= 0.

Summing and using the degree sum 2m gives 4tm <= 2B+n*t(t+1) for every positive integer t (indeed the inequality holds for all integer t). Thus the best integer upper bound from only this wedge budget is obtained by minimizing floor((2B+n*t(t+1))/(4t)). At t=2, every one-rare counterexample must have B>=n+4 for each positive near-terminal label. Equivalently B<=n+3 gives a second rare distance. The previous linear floor bound allowed B<=n+1.

The bound is the integer-convex envelope of the degree-square count; graph and geometric constraints may strengthen it. No unrestricted proof is claimed. The native candidate proves the integer tangent and finite-sum transfer, with geometric wedge capacity as an input. The replay independently rebuilds the split tags, chord palette and budget for the unchanged deterministic baseline and checks every t in 1..n-1.

Observed: {"configurations":13289,"normChecks":1574956,"labels":27630,"tangentChecks":359923,"strictBoundImprovements":877,"oldWedgeCertificates":13203,"convexWedgeCertificates":13277,"newBeyondOldWedge":74,"failures":0}.
