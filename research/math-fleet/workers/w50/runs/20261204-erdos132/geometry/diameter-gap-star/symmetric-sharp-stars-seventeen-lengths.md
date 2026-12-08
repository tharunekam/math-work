# Seventeen distinct lengths in a symmetric sharp two-star frame

In the disconnected sharp two-star case from [the equality theorem](sharp-two-cover-finite-cutoffs.md), assume the two low leaf angles θ₀,φ₀ are equal. This includes all isosceles low frames whose equal legs are symmetric around the perpendicular bisector of the unit-distance hubs. For every 1<D<√2, the forced endpoints and occupied disk switches already give **at least seventeen different positive distances**. Consequently no such planar configuration at any order n≤34 can have only one rare distance: sixteen non-diameter classes would require at least 16(n+1) unordered pairs, already exceeding the available pairs after charging the diameter for all n≤34. For larger D the separate √2 theorem applies. This particular equality-family result does not use the seven-concyclic-site theorem.

Write w=sqrt(D²−1), 0<w<1, a=(0,0), c=(1,0), x=(1/2,√3/2). In the symmetric frame D cos θ₀=1, so the low leaves are b=(1,w), d=(0,w). Put

    P=3+2w²−w⁴,  Q=4−w⁴,  S=4−w².

In the checker coordinates are doubled and the forced sites a,c,x,u,v,b,d,y are respectively

    (0,0), (2,0), (1,√3), (1−w²,√P), (1+w²,√P),
    (2,2w), (0,2w), (1,√P−√Q).

The last is the occupied lower switch from the cutoff proof. The c,b boundary switch and its mirror are l=(2−√S,w), r=(√S,w). The checker certifies throughout 0<w<1 that l is strictly within the four other defining disks. Since its squared distances to c and b equal four, and the two circles meet transversally, it is a genuine switch and hence an actual site. Reflection gives r.

These first ten sites give seventeen generically different squared lengths. For any two symbolic expressions, compute their successive sign norms in the multiquadratic algebra with radicals √3,√P,√Q,√S. Equality of the chosen real values forces the resulting rational integer polynomial to vanish. Powers of w and w−1 are discarded because the interval is open. On a dyadic cell a single strict sign for all Bernstein coefficients proves that the polynomial has no zero there. The verifier also encloses the positive real square roots and all squared distances using exact integer floor/ceiling at binary precision 60, to eliminate spurious roots from conjugate signs. Potential remaining equality pairs are connected; the number of connected components is a lower bound on the number of distinct values.

When the first ten sites alone leave too few guaranteed values, the verifier also authenticates the inner b,v unit-circle intersection and its reflection. In doubled coordinates let L²=|b−v|² and let m=(b+v)/2. The two centers b,v have squared norm 4D² about a. Their inner switch is

    z=(1−sqrt((16−L²)/(16D²−L²)))m.

The formula is the perpendicular-bisector altitude identity for radius two in doubled coordinates. On each cell where these sites are used the checker proves strict membership of z in all four remaining disks. Since b,v are distinct and their separation is below two in the original coordinates, these are actual transverse switches. Pairwise disjoint positive rational intervals from the augmented twelve-site distance list then certify the count.

The deterministic exact checker completes on 44 dyadic cells of maximum depth seven. The input table has 17 distinct symbolic expressions and 132 normalized nonconstant pair-difference norms. All four global first-switch checks pass each on the whole interval using Bernstein signs plus their central sample. Its output has no unresolved cells. The code does not use a floating-point polynomial root, numerical trigonometry, a Gröbner-basis service, or an assumption that the generic spectrum remains distinct at exceptional parameters. This is an exact arithmetic replay of an ordinary proof; a kernel-checked upstream theorem is separate.
