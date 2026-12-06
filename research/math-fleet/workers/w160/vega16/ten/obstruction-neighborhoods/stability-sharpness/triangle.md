# Capacity stability in a triangle-free graph

Let G be a finite loopless simple graph. For a nonnegative vector y write Q(y)=Σ_{ij adjacent} y_i y_j, so both orientations of every edge enter. Normalize capacities to total one and feasible halves to total one-half. Given a feasible t at the first capacities w, clip z=min(t,v) at the second capacities v, and fill to s=z+x≤v. Write a=Σx=1/2−Σz and b=Σz=1/2−a. Then a≤min(1/2,‖w−v‖₁/2). The existing W160 filling argument supplies x≥0.

Suppose G is triangle-free. For each vertex take its neighbor mass under x, and let M be the largest. A vertex attaining M has an independent neighborhood. Thus the M² ordered pairs of mass inside that neighborhood contribute zero to Q(x), giving Q(x)≤a²−M². The new cross contribution is at most 2bM. When a≤1/4 we have M≤a≤b, so

Q(s)−Q(t) ≤ Q(s)−Q(z) ≤ 2bM+a²−M² ≤ 2ba = a−2a².

For larger a use the weighted Mantel inequality Q(s)≤(Σs)²/2=1/8. One proof is to take any two nonadjacent positive coordinates and move their combined weight to the one of larger neighbor mass. This never reduces the energy, since the dependence on the transferred mass is affine and there are no self-loops or edge between the two coordinates. Repeating produces support on at most an edge, where the inequality follows from 2uv≤(u+v)²/2.

For U=min(1/4,‖w−v‖₁/2), the function a−2a² increases on [0,1/4] and attains 1/8 at 1/4. It follows that s can always be chosen with Q(s)≤Q(t)+U−2U². Taking infima in both directions gives the same modulus for the infimum of feasible energies. For a center with h=1/25−Q(t)≥0, the guaranteed closed ℓ¹ radius is (1−√(1−8h))/2. The rational choice 2h+4h² also works, since h+2h²≤1/4 and (h+2h²)−2(h+2h²)²≤h. The argument proves a universal sufficient bound; extremality on triangle-free graphs has not been established.

For a fixed witness t, let B=max_i Σ_{j adjacent to i}t_j. Weighted Mantel applied to x yields the simultaneous bound Q(s)≤Q(t)+2Ba+a²/2. The convexity of the coordinate clipping loss then gives the same whole-polytope argument as the general ray certificate. The verifier checks the actual ten-class graph has no triangle and repeats the 59-center, 590-ray computation. Every certified dyadic ray on the grid of denominator 1,048,576 increases by at least 147 and at most 4,371 steps over the previously recorded generic bound. The data give exact upper endpoints under this particular certificate. These results concern proper subregions and do not add a whole-simplex count.

## Clique number

For clique number at most r≥2, the same proof gives U−rU²/(r−1), where U=min((r−1)/(2r),‖w−v‖₁/2). Indeed weighted Motzkin–Straus on a graph of clique number k gives Q(y)≤(1−1/k)(Σy)² by the nonadjacent-coordinate merging argument above, followed by Cauchy–Schwarz on the final clique. Every neighborhood has clique number at most r−1. Its missing mass is therefore at least M²/(r−1) inside the complete ordered sum, giving Q(s)−Q(z)≤2bM+a²−M²/(r−1). When a≤(r−1)b the right side increases with M up to a. For larger a, the global weighted Motzkin–Straus bound on s supplies (r−1)/(4r), exactly the maximum of the displayed modulus. The case of an edgeless graph has zero energy identically.
