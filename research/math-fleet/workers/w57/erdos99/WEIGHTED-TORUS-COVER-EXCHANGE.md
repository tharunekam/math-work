# Weighted torus exchanges and diameter-cover costs

2026-12-10 UTC, w57 generation 3. Independent written mathematical argument; not Lean-formalized or independently reviewed. Extends TWO-HARMONIC-DISK-DISCREPANCY.md and FACE-LATTICE-DISCREPANCY-EXCHANGE.md. Instead of removing every site in a unit buffer of a trial packing domain, remove just the actual blockers. This is an exact comparison of original optimizers, with adaptive shared blocker and cover costs, not a claim that the inserted triangular lattice was present originally.

## 1. Product-phase necessary condition

Let A be an original finite one-separated global n-point diameter optimizer, H=conv(A), D=diam(A), n>=2. Assume int(H) is nonempty. Let V_1,...,V_l be any bounded Borel subsets of int(H), with all distances between different V_i at least 1. For each i choose an independently rotated unit triangular lattice Lambda_i of cell area delta=sqrt(3)/2. Write T_i=R^2/Lambda_i with normalized Haar measure, and choose independent uniform phases t_i in T_i. Let Q_i(t_i)=V_i intersect (t_i+Lambda_i), N_i=|Q_i|, mu_i=area(V_i)/delta. These are finite sets; their union Q has separation at least 1.

For each a in A define U_{ai}=V_i intersect open B(a,1), and let B_{ai}(t_i) indicate that a point of Q_i is strictly less than one from a. It is precisely the indicator of the torus projection of U_{ai}. This is Borel: partition the plane into countably many Borel translates of a half-open fundamental parallelogram; the projection is a countable union of translated Borel subsets therein. Write p_{ai}=integral B_{ai}, and p_a=1-product_i(1-p_{ai}). Then p_a is the exact probability that a is blocked by at least one trial, with overlaps between different trials counted only once. Also p_{ai}<=min(1,area(U_{ai})/delta), by the union bound or periodized count.

Take any vertex cover C of the ORIGINAL diameter graph. For each phase tuple, delete C and every blocked site outside C. Insert Q. All old-old distances are now strictly below D, and all distances with a trial endpoint are strictly below D, since Q is in int(H) and diam(H)=D (extend a ray from the other point through the interior endpoint to get a strictly longer segment in H). Distances are at least one by blocker deletion, including preventing coincidences. The total count is n-|C|+G_C(t), where

    G_C(t)=sum_i N_i(t_i) - sum_{a in A minus C} [1-product_i(1-B_{ai}(t_i))].

If G_C(t)>=|C|, retaining n sites and, if needed, scaling down to minimum distance exactly one contradicts original global optimality. Therefore for EVERY tuple t,

    G_C(t)<=|C|-1.                                      (1)

This is an integer bound even on phases of measure zero. Tiling gives E N_i=mu_i, so

    sum_i mu_i - sum_{a in A} p_a
        <= sum_{a in C}(1-p_a)-1.

The left side is independent of C. Taking a minimum weighted original diameter vertex cover, with nonnegative weights w_a=1-p_a, gives

    sum_i mu_i - sum_{a in A} p_a <= tau_w-1,            (2)

where tau_w=min_C sum_{a in C} w_a. In particular weighted cover removal is cheap for terminals likely to be blocked by the inserted lattice already. This formula is stronger than charging the complete buffer or the unweighted full cover after the same expected blocking cost. It needs no common phase or shared face, only pairwise separation of the trial domains. For deterministic trial phases an even sharper adaptive inequality is |Q|<=|B|+tau(A minus B)-1, where B is the set of actual blocked original sites and tau(A minus B) is the cover size of the original diameter graph induced on the remaining old sites. Same deletion and strict interior argument.

## 2. Fourier gain after accounting for actual blockers

For xi in the dual Lambda_i^* define
    a_i(xi)=delta^(-1) integral_{V_i} exp(-2*pi*i*xi dot x) dx,
    b_{ai}(xi)=integral_{T_i} B_{ai}(t_i) exp(-2*pi*i*xi dot t_i) dt_i.
The first is the Fourier coefficient of N_i. The second is a coefficient of the *union projection*, not in general the area integral of U_{ai}, since multiple lattice trial points can block the same a. At xi=0 it is exactly p_{ai}.

For a fixed cover C put
    h_C=|C|-1-sum_i mu_i+sum_{a notin C} p_a.
By (1) the product-torus deficit |C|-1-G_C is nonnegative of mean h_C. Consequently the modulus of every nonconstant coefficient of G_C is at most h_C. With a nonzero frequency xi supported only on coordinate i this gives

    h_C >= |a_i(xi) - sum_{a notin C} b_{ai}(xi)
                              product_{j != i}(1-p_{aj})|.        (3)

More generally for a product frequency with nonzero xi_i precisely on J, |J|>=2, it gives

    h_C >= |sum_{a notin C} product_{i in J} b_{ai}(xi_i)
                              product_{j notin J}(1-p_{aj})|.      (4)

Proof: expand G_C=sum_i N_i-|A minus C|+sum_{a notin C} product_i(1-B_{ai}). Integrals factor by independent Haar measures. The coefficient of (1-B_{ai}) is 1-p_{ai} at zero and -b_{ai} otherwise. The N_i contribute only to single-coordinate frequencies. This gives (3); for (4) the factor (-1)^|J| drops out under modulus. The nonnegative-deficit bound follows directly from |integral deficit times a character|<=integral deficit. A nonconstant G_C cannot attain its bound almost everywhere. In particular if h_C=0, all these coefficients vanish, and (1) gives G_C=|C|-1 almost everywhere. The additional constraints couple different trial regions through shared original blockers; ignoring their shared deletions would lose the product factors.

The blocker-projection correction in (3) is essential: a large discrepancy of the trial count alone need not be a discrepancy of actual net cardinality. Equations (2)-(4) are simultaneously necessary for every eligible family of regions, rotations and original covers.

## 3. Explicit discount for disk buffers

For V_i an open or closed disk of radius R_i contained in int(H), centered at c_i, define d=|a-c_i|-R_i. If d>=1 then p_{ai}=0, as conflict distances are strict. If d<=-1/sqrt(3) then p_{ai}=1, because every unit triangular lattice translate has covering radius 1/sqrt(3) (partition into equilateral triangles and maximize distance to the nearest corner at the circumcenter). For the boundary equality case of an open disk, exceptional phases have measure zero: the candidate closest lattice site can lie on the circle at the exactly covering radius; at worst a finite set of phases per fundamental cell. If 0<=d<1, the disk is contained in the half-plane at signed distance d from a on the inward side of its nearest supporting line. Hence U_{ai} lies in a circular cap of the open unit disk about a, giving

    p_{ai} <= min(1, (acos(d)-d*sqrt(1-d^2))/delta).       (5)

The cap area is the integral from d to 1 of 2*sqrt(1-u^2) du, giving the stated elementary formula. For d>=sqrt(3)/2 the cap has diameter <=1 and U_{ai} has all distinct distances strictly below one: points of the cap lie within angular sector of half-angle acos(d)<=pi/6 from the inward normal, and the maximum distance in the closed cap is attained at its arc endpoints (the closed cap is the convex hull of its circular arc, whose angular width <=pi/3); the open unit disk excludes both endpoints. Thus the torus projection of U_{ai} is injective, and p_{ai}=area(U_{ai})/delta, with the same bound (5). For all other sites the trivial bound 1 is valid.

This is an exact soft buffer replacement for the full-buffer cost in TWO-HARMONIC-DISK-DISCREPANCY.md, and can be combined with (3) instead of separately charging every site in the collar. The cap discount and the weighted cover account for old terminal sites even if the disk itself stays strictly inside H. For a family of disks with mutual set-distance >=1 the same weights compose via the independent product probabilities, without double-counting shared blockers.

## 4. Remaining gap

The verified positive-density original nonunit matching and the macroscopic off-core localization do not yet supply a family of V_i violating (2) or (3)-(4). In a nearly dense patch the expected gain can still be negative, and an O(R) boundary cost can exceed the O(sqrt(R)) disk count discrepancy. The two-harmonic boundary result can now be applied to the adjusted net coefficients only after bounding the actual blocker Fourier terms. Neither the existence of an exact unit triangle in the original optimizer nor the unrestricted root is claimed. No native checker result is asserted for this note.
