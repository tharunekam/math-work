# Shared-contact rigidity and direct trapezoid products

The Lean sources are committed at e308879386a6c343ece23a0256646ebb49aa3cb6. Both files have complete proof terms and zero proof holes. Native elaboration and axiom checking remain pending in the pinned companion build.

## Shared contacts

Suppose distinct observers u and v have the same two distinct contacts a and b at squared distance s. The four-point planar Gram determinant factors as

`2 dist(u,v)^2 dist(a,b)^2 (4s - dist(u,v)^2 - dist(a,b)^2)`.

Both distance factors are positive. Hence the two chord squares sum to 4s. The existing four-cross-distance identity shows that every p,q lying within squared distance s of both observers satisfy dist(p,q)^2 ≤ dist(a,b)^2.

Equality forces p and q to have squared distance exactly s from both observers. The existing two-circle intersection theorem then places each in {a,b}. If a finite endpoint set has a diameter mate for each member and dist(a,b) does not exceed that diameter, every member lies in {a,b}.

The exported observer_unique theorem therefore makes every two-contact pair identify a unique observer whenever the endpoint set contains at least three points. It applies at arbitrary scale and has no diameter-to-penultimate ratio assumption. This supplies the geometric premise for excluding repeated two-contact masks in the twelve-endpoint counting argument.

## Trapezoid products

Let a denote the common squared side length, d the common squared diagonal length, and x,y the other two squared side lengths. The planar determinant factors as

`gramPolynomial a d x y d a = 2 (2a+2d-x-y) (xy-(d-a)^2)`.

The assumptions a>0, x≤d and y≤d make the first factor positive. Thus xy=(d-a)^2. For positive ordinary lengths L<D, this gives the ordinary side product D^2-L^2. The partner_order theorem transports that common positive product to a strict reversal of the side-length ordering.

The direct Gram derivation supplies the geometric premise used by the C11 trapezoid-product propagator. The finite support-table transport remains part of the full domain-trace assembly.

## Independent arithmetic checks

Exact BigInt evaluation checked the first displayed Gram factorization at all1331 triples from [-5,5]^3 and the trapezoid factorization at all4096 quadruples from [-3,4]^4. The Lean sources use ring normalization and the geometric Gram theorem. The finite evaluation receipt supports source review while native Lean acceptance remains outstanding.

The companion grader now includes26 modules. It audits all ten new exported declarations and retains the existing24 modules. Both Windows and ARM source lists and path triggers include every module.
