# Simultaneous reflection-partner penalty (G25)
 
Strengthens quadratic_trace_window.md: the two reflection capacities about 0 and -1 can be used jointly, rather than treating the same special quadratic sector independently. This is a graph-applicable algebraic obstruction, not an exclusion of every witness or a solution of the Ramsey root.

## 1. All other mixed quadratic deficits are nonpositive at square degree

Use d=m^2 and D_-(f)=-2 sum lambda(lambda^2-d)-sum (lambda^2-d)^2, summing over both roots. The trace-window identity in the preceding note gives D_-(f)<=0 for integral trace a other than -1,-2. At a=-2, write f=X^2+2X-b, b>0 integral. Then

    D_-(f)=2-2(b-d+1)^2.

This can be positive only at b=d-1. But X^2+2X-(d-1)=(X+1-m)(X+1+m) is reducible. Consequently every irreducible mixed-sign quadratic except a trace -1 polynomial within the stated window has NONPOSITIVE deficit. The earlier +2 per ordinary pair can be dropped entirely for square degrees. For trace -1 f=X^2+X-b, b in [d-m+1,d+m-1], with k=b-d,
    D_-(f)=2d+1-2k(k-1)>0,
    E(f)=sum (lambda^2-d)^2=2d-1+2(k+1)^2.

## 2. Two partner types, one joint capacity

Let m>=2. For each special f=X^2+X-b in the window, define two distinct monic irreducible reflection partners

    g=f(-X)=X^2-X-b,
    h=f(-X-2)=X^2+3X+2-b.

Both are mixed sign because b>=d-m+1>=3. Distinct f's have distinct g's and h's; their traces +1 and -3 prevent cross-collisions between the partner types or with f. Use complete factor multiplicities a_f,a_g,a_h after omitting the principal root (if its factor has degree>1 reserve one copy as an incomplete factor). Set

    C_f=min(a_f,a_g+a_h),
    M_f=2 max(0,a_f-a_g-a_h).

Choose C_f copies of f and pair each with one distinct available copy of either g or h. This is a disjoint grouping, since no partner can belong to two different f's. Set C=sum C_f, M=sum M_f. In particular M+4C<=N-1, and M is at most either independently canceled special mass. Define W=sum_f M_f (d+1/2-(b-d)(b-d-1)), so W<=(d+1/2)M. This is the same weighted window as before, but after jointly consuming both reflection partner supplies.

For each scalar root lambda,
    D_-(lambda)+D_-(-lambda)=-2 E(lambda),
    D_-(lambda)+D_-(-lambda-2)=2-2 E(lambda+1).
As f has trace -1, shifting its two roots by 1 negates and exchanges them, so E of its shifted pair equals E(f). Therefore

    D_-(f)+D_-(g)=-2E(f),
    D_-(f)+D_-(h)=4-2E(f).

Both are <=-(4d-6) by E(f)>=2d-1. Thus these pairings not only remove the selected special copies from the positive-deficit supply, but consume a strict deficit budget of at least 4d-6 for each matched pair of factors.

The transformation lambda -> -lambda-1 leaves each f invariant and interchanges g,h. Hence C,M,W are exactly invariant under the transformation. This uses complete factor copies, not an assumption about choosing the same opposite eigenvalue pairs in two separate cancellations.

## 3. Exact aggregate inequalities

For an integer symmetric A, remove the principal root lambda0. Put E,T,R,D as in quadratic_trace_window.md (R=sqrt(N E), D=-2T-E). Let H count roots of mixed-sign factors of degree>=3 in the remaining spectrum. Let epsilon<=1 count the one possible incomplete mixed quadratic conjugate. For the one-sign factors, use the previous complete-factor norm P/h0 (h0 denotes the principal denominator, not the reflection partner polynomial). The one-sign deficit is <=6R-4d log(P/h0); the H+epsilon deficit is <=d(H+epsilon)+R. The combined groups contribute <=-(4d-6)C, the remaining ordinary mixed quadratics <=0, and the remaining special quadratics exactly W. Consequently

    d(H+epsilon)+W >= D+4d log(P/h0)-7R+(4d-6)C.      (J)

In particular
    d(H+M+epsilon)+M/2 >= D+4d log(P/h0)-7R+(4d-6)C.

There is NO additive N error in this weighted version. Apply the same argument to -(A+I) removing the transformed principal root. Its deficit is D'=2T'-E'=D+N-1-2lambda0, by the earlier exact shift identity. Its higher mixed count, incomplete conjugate, norm, and R may differ, but C,M,W are unchanged. Thus the two inequalities hold for the SAME joint special mass and weighted mass. Unlike full opposite-pair cancellation, the joint grouping does not require unique principal absolute value; it only reserves the incomplete principal factor.

## 4. Consequences for actual minimum-degree graphs

With the previous uniform near-square estimates, (J) at any fixed offset j implies, for both shifts separately,

    H/N+W/(Nd) >= 2(1-rho)-beta+2alpha
       + 4 log(P)/N + 4C/N - O(d^(-1/2)).
 
Here beta=(N-1-d(d-1))/d, alpha is mean surplus, rho=tr(A^3)/(Nd), and the principal denominator is negligible. Since W<=(d+1/2)M, the same lower bound holds with (H+M)/N on the left (absorbing O(1/d)). This strictly strengthens the separate-reflection restrictions whenever both partner populations overlap and/or C is extensive. In particular, for triangle-free regular square-degree witnesses at the nearest bands with o(N) higher-degree factor roots,

    M/N >= 1/2+4C/N-o(1),
    M+4C <= N-1.

Thus limsup C/N<=1/16. The forced special quadratic multiplicity is in copies left over AFTER removing the combined capacities a_g+a_h, not merely either one. More generally alpha and the nonnegative norm term can only strengthen the bound. All those surviving special modes correspond to the integer signed-distance eigenvalues in [-m,m-2] from the preceding note and cancel under half-shift reflection.

Exact finite regular theorem (both nearest bands, d=m^2>=10000, tau<=Nd/10): from the previous arithmetic D,D'>=0.297 Nd, R,R'<=0.0138 Nd, M<=N<=Nd/10000, and h0=1. The joint inequality gives

    d(H+M) >= Nd/5 + (4d-6) C.

Indeed 0.297-7*0.0138-1/20000=0.20035>1/5. H can be taken as the mixed higher-degree mass for either shift. If all factors have degree at most 2, M>=N/5+(4-6/d)C, and at least one integer signed-distance eigenvalue in [-m,m-2] has that mass divided by 2m-1. Also if H=0, the exact joint packing and deficit give
    (8d-4)C <= (d+1/2)N-D+7R
(dropping the nonnegative norm term when the principal is integral).

## 5. Strict genuine graph control

Take b=8, reference m=3,d=9. Form a disjoint union of:
  * a triangle with 8 leaves attached at each of two vertices (19 vertices);
  * a double star with 8 leaves at each endpoint of its central edge (18 vertices);
  * a double star with 2 and 18 leaves at its two centers (22 vertices).

Every component is C4-free. The first component's antisymmetric subspace has factor f=X^2+X-8; its symmetric nonzero factor is X^2-X-10. The second component has f and g=X^2-X-8, since its nonzero polynomial is X^4-17X^2+64. The last has h=X^2+3X-6 and its zero reflection, since its nonzero polynomial is X^4-21X^2+36. All factors are irreducible over Q as their discriminants are nonsquare. The principal root comes from the zero reflection of h, not f,g,h. Thus the complete multiplicities are a_f=2,a_g=a_h=1. Both separate reflections leave two special roots, but the joint supply leaves zero and C=2. Exact characteristic polynomial factorization of the 59-vertex genuine graph confirms the ledger. The reference d=9 is NOT its actual minimum degree; this is a positive control for the general matrix theorem, not a near-Ramsey realization.

The companion exact audit covers actual graphs and synthetic spectra, both transformed lists, and integer arithmetic. The eight new Lean scalar lemmas verify the minus-two defect, reflected identities, energy penalty, finite mass and packing estimates. The full factor decomposition, norm argument and graph asymptotic theorem remain mathematical. No universal forbidden-order or novelty claim.
