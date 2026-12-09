# Thin zigzag shell replacement, including a single regular ring

December 7 UTC, w57 generation 2. Written mathematics only. New strict same-cardinality comparison with an arbitrary retained core, without a second regular ring, packing-density theorem or lattice hypothesis.

## General finite criterion

Let A be a finite one-separated plane set contained in the closed disk of radius R>=1000 about O. Let D=diam(A), let C be the sites of A at radius <= R-1-5/R, and put

    m = floor(pi / arcsin(1/(2R))).

If |A minus C| <= m and D>2R-2/R, there exists an exactly |A|-point one-separated competitor of diameter <=2R-2/R < D, retaining C before possible normalization of minimum separation. In particular every global optimizer under the diameter and enclosing-radius hypotheses must have at least m+1 sites outside the smaller disk. This necessary boundary count does not require triangle-freeness or regularity of the original outer sites.

For the previously open single regular odd ring case, let the ring have order m and radius R=1/(2 sin(pi/m)), with its diameter equal to D. If every nonring site has radius <=R-1-5/R, A is not optimal: the saving is at least 3/(2R). Thus a global optimizer containing such a ring must have another site of radius strictly greater than R-1-5/R. This is a much thinner extra clearance requirement than the two-row replacement in TWO-RING-ZIGZAG-REPLACEMENT.md.

## Explicit competitor

Set t=1/R^2, s=R-1/R, r=R-5/R, theta=2pi/m. The m of the criterion is >=4R-1 (since arcsin(y)<=pi*y/2 for 0<=y<=1), so m>=3. Also sin(theta/2)>=1/(2R) by definition of m. We construct m sites with alternating radii s,r,s,r,... . For even m all angular gaps are theta. For odd m, the first and last radii are s; give their closing angular gap

    alpha=max(theta,2 arcsin(1/(2s)))

and give the other m-1 gaps the common angle

    beta=(2pi-alpha)/(m-1).

For even m put beta=theta. We have beta<=theta and beta>=(1-t)theta. To verify the latter in the odd case, put x=arcsin(1/(2R))<=theta/2. The arguments 1/(2R), 1/(2s) lie in [0,.001] and the derivative of arcsin on that interval is <=1.001. Therefore
    arcsin(1/(2s))-x <= 1.001 * (1/(2R))*t/(1-t) <= 2xt.
Hence alpha <= (1+2t)theta and beta>= (1-2t/(m-1))theta >=(1-t)theta. Both gaps are positive and <pi, and beta is the minimum gap. Concavity of sine on [0,pi] yields
    sin(beta/2)>=(1-t)sin(theta/2)>=(1-t)/(2R).

The alternating neighboring pair has squared separation
    (s-r)^2 + 4sr sin(beta/2)^2
    >= 16t + (1-5t)^2(1-t)^2
    >= 16t + (1-6t)^2
    >= 1+4t.
Here sr>=r^2, and (1-5t)(1-t)>=1-6t>0. The odd closing pair, both of radius s, has distance 2s sin(alpha/2)>=1 by definition. For any pair not adjacent in the cyclic order, both angular arcs contain at least two gaps, so the smaller arc lies in [2beta,pi]. Since beta<=theta and m>=3999, cos(beta/2)> .95. Its separation is at least
    2r sin(beta) =4r sin(beta/2)cos(beta/2)
    >= 1.9 (1-5t)(1-t)>1.
Thus the shell is one-separated. Every retained core point has radius at most R-1-5/R=r-1; its distance from any new site is >=1 by the reverse triangle inequality. The shell and C are disjoint. Select exactly |A minus C| of the m new sites. The union with C has cardinality |A|, is one-separated, and is contained in radius s (the core radius is strictly below s). Thus its diameter <=2s=2R-2/R. If its attained minimum separation exceeds one, divide by that separation to get an admissible exact-minimum-distance competitor, which cannot increase the diameter. This is a strict global comparison at fixed cardinality, not a continuous deformation preserving the old contact graph.

## Single regular ring application

An odd regular unit-side ring of full diameter has D=2R cos(pi/(2m)). It forces the whole original set into radius R: a point at radius >R has an opposite ring vertex within angle pi/m of the opposite ray, making its squared distance strictly greater than 2R^2(1+cos(pi/m))=D^2. The criterion's integer m is the original order. Also 4R^2-D^2=4R^2 sin(pi/(2m))^2<=1 because sin(pi/(2m))<=sin(pi/m)=1/(2R). Thus 2R-D<=1/(2R), so D-(2R-2/R)>=3/(2R)>0. This proves the stated exclusion even for an arbitrary core. It does not exclude a core with sites in the radial interval (R-1-5/R,R-.86), which is compatible with the old ring by the previous clearance estimate. No proof of the new occupancy bound's violation in general optimizers is known.

## Next mathematical obligation

The shell construction replaces a complete regular ring by a slightly nonconvex one, avoiding the convex-perimeter barrier in LOCAL-MINIMA.md without changing the core. It gives an exact radial population test for all optimizers enclosed in a disk with D>2R-2/R. To use this toward the root, one must handle near-boundary core sites, or obtain a different global rearrangement; the disjoint nonunit matching theorem alone does not provide the required clearance. This note is not a Lean checker receipt and does not prove the universal exact unit-triangle conjecture.
