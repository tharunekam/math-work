# The quartic midpoint equation forces every planar cubic field to be constant

Let C be a C¹ field of real symmetric cubic tensors on a connected open subset of the Euclidean plane. Assume Jones's quartic first-jet equation Q_C(DC)=0 from OrthogonalCubicRigidity.md. Then C is constant. The sixth-order equation, positivity assumption, and hypotheses on the rank of C are unnecessary for this planar conclusion.

## Classification of the algebraic kernel

For a nonzero cubic choose a unit maximizing vector as the first orthonormal basis vector and divide by its positive maximum. In coordinates the cubic is x³ + 3bxy² + cy³. The x²y term vanishes by the derivative test on the unit circle. The order-two derivative test at (1,0) gives b≤1/2. At (1/2,±√3/2) the average cubic value is (1+9b)/8 and is at least −1 by oddness and normalization, so b≥−1.

Let A0,…,A3 and B0,…,B3 be the four cubic coefficients of the jet in the first and second derivative directions, with each mixed coefficient counted once. Order the 10 equations by output component, then by ascending y degree. The verifier produces the complete 10-by-8 matrix directly from the tensor contractions. Row 0 gives A0=0. Number the remaining rows 1,…,9. If b differs from −1/2 and 1/5, rows 5 and 1 give A1=B0=0. Rows 2 and 6 give A2=B1=0, as their determinant is 4(2b²+4b−7), nonzero on [−1,1/2].

* If bc≠0, subtract twice row 4 from row 8 to get A3=4B2. Row 7 now gives (16−8b)B2=0 and row 4 gives B3=0.
* If c=0 and b≠0, rows 4 and 9 give B3=0 and A3=2B2/5. Nonzero B2 would force b=−5/17 from row 3 and b=5/34 from row 7.
* If b=0, the remaining equations force A3=B2=0 and cB3=0. At c=0, B3 is the only free variable.

At b=1/5 the minor obtained by omitting rows 1 and 2 after deleting the A0 pivot is a positive multiple of 192+5460c²+7625c⁴. At b=−1/2, omitting rows 5 and 9 gives 4590c(2c²−1), and omitting rows 4 and 5 gives 51(289−886c²+616c⁴), excluding c=0. Direct substitution verifies nullity one at c=±1/√2. The cubic then factors as (x−cy)²(x+2cy), and the two factors are orthogonal.

Consequently the only nonzero singular cubics are, up to orthonormal frame and nonzero scale, pure cubes and squares of one linear form times an orthogonal linear form. At representative coefficients (1,0,0,0) the kernel generator has B3=1 and all other entries zero. At representative coefficients (0,1,0,0) a generator is (−8,0,1,0; 0,4,0,2). Both have a nonzero last component.

## Differential exclusion

Write arbitrary coefficients as p,q,r,s for the cubic p x³+3q x²y+3r xy²+s y³. In any fixed orthonormal frame put U=p²+3q²+3r²+s², V=(p+r)²+(q+s)², and E=(U−3V)(ps−qr). Let Δ be the homogeneous binary cubic discriminant. Both E and Δ vanish on the full singular cone: pure cubes have ps=qr, the orthogonal square-times-linear orbit has U=3V, and both families have a repeated linear factor.

If DC were nonzero somewhere there would be a nonempty open set where DC≠0 and hence every C value is singular. It contains a point with C≠0, as a field identically zero on that set would have zero derivative. Choose one fixed orthonormal frame and one constant scaling that normalize C *at that point*. The identities E(C)=Δ(C)=0 still hold throughout the open set. At the pure cube the differential dE is −2 ds. At (0,1,0,0) the differential dΔ is −108 ds. Differentiating in the second coordinate forces B3=0 in either case, killing the entire one-dimensional kernel and contradicting DC≠0 there. Thus DC vanishes everywhere, and connectedness gives the assertion.

The verifier checks the elimination minors, kernel bases, factorization and stratum derivatives over exact coefficient fields. This is a first-order proof of the planar conclusion of the rigidity theorem of JD Jones. The tensor equation and the original all-dimensional theorem are due to Jones. The coordinate classification and transverse derivative argument were developed in the W100 research effort. A full Lean formalization of the planar differential argument is pending.
