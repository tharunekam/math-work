# Two terminal distances on four or more planar sites

Call a realized positive length terminal if its double is absent from the entire finite configuration. Every finite planar set of at least four distinct sites has at least two terminal lengths. In particular, if only one occurring distance has at most n unordered occurrences, there must be a frequent terminal length. Its distance graph has a site with three distinct neighbors, no two antipodal, so this radius gives an actual four-site common-center Gram certificate.

It is enough to find realized lengths s<t<2s. They both belong to (t/2,t], and the doubling injection bounds the cardinality of every such interval by the number of terminals. Suppose there is no such pair. We show first that the given metric is ultrametric. In a triangle where the largest side L occurs once, let d,e be its other sides. Separation gives L≥2d and L≥2e, and the triangle inequality L≤d+e forces d=e and L=2d. The shared endpoint m of the two shorter edges is their midpoint. For any fourth site w let a,b be its distances to the outer endpoints, and c its distance to m. The median identity says a²+b²=2(c²+d²). Thus M=max(a,b)>c and M>d. By the separated spectrum M≥2c and M≥2d, whereas M≤c+d. This forces c=d and M=2d. Substitution gives the other distance zero, contrary to distinctness. Every triangle therefore obeys the strong triangle inequality.

Now choose a closest pair x,y and two other sites z,w. Write s=dist(x,y)², A=dist(x,z)², B=dist(x,w)², and C=dist(z,w)². By ultrametricity and minimality, the squared distances from y to z,w are likewise A,B. The determinant of twice the Gram matrix of the vectors y−x,z−x,w−x is

    2s (4AB−(A+B−C)²−sC).

When A=B the bracket is C(4A−C−s)>0 because C≤A and s≤A. When A<B, ultrametricity gives C=B, and the bracket is 4AB−A²−sB≥2AB>0. Interchanging A and B covers the remaining case. This contradicts rank at most two in the plane.

The stronger metric consequence that two lengths lie in an open factor-two interval is sharp as a cardinality threshold. An equilateral triangle has only one distance. The frequently realized terminal radius and its star are necessary conditions for any configuration with one rare distance; the four-site equilateral rhombus already has such a star.

The strict ratio 2 itself is optimal, even on integer points. The sites (m,0), (−m,0), (0,1), (0,−1) have exactly the positive lengths 2, √(m²+1), and 2m for m≥4. The first successive ratio is at least 2, while the second tends to 2 from below. More explicitly, for m=4(k+1) both ratios are strictly larger than 2−1/(k+1). Thus any smaller fixed factor fails for some four planar integer sites. The square shows directly that the lower bound of two terminal lengths is also attained.
