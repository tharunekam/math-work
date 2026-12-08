# Exact two-phase flexes at the endpoint-rate degeneracy

2026-12-08 UTC; w57 generation 2. Written mathematics only, not independently reviewed or Lean-verified. Inputs: NEUTRAL-STRESS-ACCELERATION.md and MINIMAL-CORE-PARALLEL-CUTS.md. This handles an equality case of the second-order criterion by an exact finite deformation, not just an acceleration test. It does not prove the universal Erdős 99 statement.

## 1. Exact realization of the endpoint-rate case

Let X be a finite labeled planar one-separated placement of diameter D>1. Let U,T denote the unit and diameter pairs. Suppose v is a weak velocity: for z=y-x, z dot (v_y-v_x) >= 0 on U and <=0 on T. For a neutral pair (zero first variation), write v_y-v_x=alpha Jz, where J is positive quarter-turn. Assume the neutral diameter rates have distinct minimum l and maximum h, and NO neutral unit rate is strictly between l and h.

Define vector coordinates for each original site x by
    B_x=(-l x-Jv_x)/(h-l),  A_x=x-B_x.
Let R(theta) be planar rotation through theta. Set
    F_theta(x)=A_x+R(theta) B_x.
This is an analytic labeled path, with F_0(x)=x. Its initial velocity is
    J B_x=(v_x-l Jx)/(h-l).
Thus every strictly signed first variation retains its sign for all sufficiently small positive theta: subtracting a common infinitesimal rotation does not change the first variation, and h-l>0.

For a neutral pair let s=(alpha-l)/(h-l). Then B_y-B_x=s z and A_y-A_x=(1-s)z. Exactly, with d=|z|,
    |F_theta(y)-F_theta(x)|^2/d^2
       = |(1-s)z+s R(theta)z|^2/d^2
       = 1-2s(1-s)(1-cos(theta)).
Consequently, for 0<theta<2pi:
* endpoint rates l,h preserve the old distance exactly;
* neutral unit rates outside [l,h] strictly increase their distance;
* neutral diameter rates strictly inside [l,h] strictly decrease their distance.

All other active pairs are strictly signed by hypothesis, and inactive constraints have finite positive slack. Choose theta sufficiently small and positive simultaneously for every pair. Then the new placement is one-separated, has exactly the original number of distinct sites, and has diameter D, since the neutral diameter family includes pairs at both endpoints. Its active graph (both types of edges) consists EXACTLY of the original neutral endpoint-rate rows. No new active pairs can appear for sufficiently small theta. In particular an original triangle-free placement remains triangle-free. If X was a global optimizer, F_theta(X) is another global optimizer, not a proof of a triangle in X. If all original active rows already have endpoint rates, there are no strictly signed active rows; the same construction is feasible for both signs of theta near zero.

The velocity of this deformation modulo common infinitesimal rotation and positive scaling is the given v. When v is nonrigid this is a nonrigid exact finite flex. For example, two distinct endpoint-rate diameter rows rotate by different angles relative to one another, so no single near-identity rigid motion realizes the entire path.

## 2. Two necessary consequences, with different quantifiers

(A) Suppose X is the original-coordinate minimum hereditary local core H as defined in MINIMAL-CORE-PARALLEL-CUTS.md. Color endpoint rows by l or h, and form the graph G of precisely these rows, including both U and T and all vertices (isolated vertices allowed). At least one connected component of G must have BOTH colors.

Indeed, if every component is monochromatic or isolated, F_theta moves each component by a rigid motion. For l-edges the B displacement vanishes, hence B is constant on that component and F_theta acts by translation. For h-edges A is constant, so F_theta acts by a rotation around that constant A. Isolated vertices may be translated. Both colors occur among diameter rows, so under the monochromatic hypothesis there are at least two components. Every pair crossing components is absent from G and therefore has strict lower and upper slack at F_theta for sufficiently small positive theta by Section 1. These arbitrarily small rigid block motions contradict the strict-slack partition principle. No assumption of global optimality at |H| was used.

(B) Fix n and D for which at least one triangle-free global optimizer exists. Among these choose X minimizing the integer |U|+|T|. This choice exists by well ordering, not compactness of the triangle-free locus. For any weak velocity satisfying the endpoint-rate hypothesis, ALL active rows must already be neutral with rates l or h: otherwise Section 1 produces another triangle-free global optimizer with fewer total active rows. Thus on this selected X the flex is two-sided, preserving all original active rows exactly. This is an existential choice of a special optimizer for a possible contradiction argument; it does not directly establish a property of every original optimizer, nor is the selected X assumed to be a minimum hereditary core.

## 3. Independent exact tight-diameter-vector lemma

Let d1=b-a and d2=d-c be distinct oriented diameter displacements of any finite one-separated placement of diameter D>1. Put u=(d1+d2)/2, w=(d1-d2)/2, and m=(c+d-a-b)/2 (difference of midpoints). The two cross distances have vectors m+u and m-u up to sign, so
    |m|^2+|u|^2 <= D^2 = |u|^2+|w|^2.
Hence |m|<=|w|, and the two same-side differences m+w and m-w have length <=2|w|=|d1-d2|. At least one same-side pair consists of distinct sites; therefore |d1-d2|>=1. Equality forces the norm bound and triangle inequality to be equalities on that pair: |m|=|w|=1/2 and m=w or m=-w. Thus the other same-side pair consists of the same site. The two oriented chords share a start or share an end, and their other endpoints form a unit pair. Conversely sharing a start or end and having the other endpoints at unit distance gives equality. The same argument with w=0 shows a diameter displacement determines its ordered endpoints uniquely. This proof includes both orientations and does not require connectedness.

Now take a neutral pair of diameter vectors d1,d2 at distance exactly one. If their rates are alpha1,alpha2, the derivative of their squared vector distance along v is
    2(d2-d1) dot (alpha2 Jd2-alpha1 Jd1).
By the equality characterization this is also the first derivative of the unit distance between their nonshared endpoints, so it must be nonnegative. If d2 is counterclockwise from d1 by the small angle delta=2 asin(1/(2D)) in (0,pi), the derivative equals 2D^2 sin(delta)(alpha2-alpha1). Thus alpha2>=alpha1. The reversed order gives the corresponding reversed inequality.

On the special contact-minimal X of Section 2(B), the exact two-sided flex implies that these rates must agree whenever the two diameter vectors are at distance one. Indeed, both signs of the first derivative must satisfy nonnegative unit variation; sin(delta) is nonzero. Equivalently the graph on oriented diameter vectors joining distance-one neighbors is monochromatic on each connected component. Since both endpoint rates occur, this graph is disconnected on that special X. This conclusion does not assume arithmetic restrictions on the diameter directions. More generally, a circular chain of tight consecutive neutral diameter vectors forces their rates to be equal by cyclic monotonicity, without contact-minimality; this requires the actual chain hypothesis.

## 4. A further consistency restriction on the endpoint graph

Orient a cycle of G cyclically. On l-rows the B increment is zero, and on h-rows it equals the original edge vector. Because B is a globally defined vertex coordinate, the sum of original edge vectors along the h-rows of the cycle is zero. By closure the sum along l-rows is also zero. A mixed cycle cannot contain exactly one edge of either color. A mixed four-cycle is necessarily a parallelogram (two edges of each color, each pair opposite in cyclic orientation). If the same-color two edges in such a cycle were both diameter edges, their opposite displacements would violate the uniqueness of ordered diameter displacements after reversing one edge. This provides an elementary consistency check on proposed two-rate flexes, rather than a claim that all mixed cycles have length four.

## 5. Scope and remaining gap

This gives an exact continuation through the endpoint-only stress degeneracy identified in NEUTRAL-STRESS-ACCELERATION.md, plus new rigidity and diameter-vector adjacency constraints. It yields another optimizer, or a contradiction on the minimum hereditary core under the additional monochromatic-component hypothesis, not an unrestricted strictly shortening deformation. Neither a weak motion satisfying the rate hypotheses nor the monochromatic-component property has been established for arbitrary triangle-free optimizers. The original nonunit matching and universal exact triangle root remain unresolved. No official proof or kernel acceptance is asserted.
