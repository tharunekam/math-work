# Uniform arithmetic thin-annulus bound and exceptional diameter terminals

2026-12-12. Bounded independent continuation for Erdos99.erdos_99, run w57-erdos99-20261205. Written mathematics, not Lean verified. Improves the very-small-error regime of ANNULAR-TERMINAL-LABELS.md. Uses the already verified original chord-count input (47478956837).

## 1. Uniform shifted thin-annulus counting

Let L=Z+Z omega, omega=exp(i pi/3), Q(a,b)=a^2+ab+b^2. For every eta>0 there is C_eta, independent of c in R^2, D>=160 and 0<=epsilon<=1/(100D), such that

    # {z in L : ||z-c|-D| <= epsilon}
       <= C_eta D^eta (1+D epsilon^(1/3)).                 (1)

This also holds for every translate and rotation of L. Neither c nor D need be algebraic.

A circle through three noncollinear lattice points with pairwise distances <=3D contains O_eta(D^eta) lattice points. Translate one point to zero; the other two are v_i=a_i+b_i omega. Its center u=alpha+beta omega solves

    (2a_i+b_i)alpha+(a_i+2b_i)beta=Q(a_i,b_i).

The nonzero determinant has absolute value q=|3(a_1 b_2-a_2 b_1)|. By Cramer's rule q u belongs to L. In orthonormal coordinates q=2 sqrt(3)|det(v_1,v_2)|; solving 2 v_i dot u=|v_i|^2 gives

    q |u| <= sqrt(3)(|v_1|^2 |v_2|+|v_2|^2 |v_1|)<=100D^3.

Every lattice point z on this circle injects into the norm shell Q(q(z-u))=Q(qu)=M, with 1<=M<=10000D^6. The Eisenstein ring is Euclidean; prime factorization bounds the number of elements of norm M by 6 tau(M): split primes contribute exponent+1, ramified and inert primes at most one choice, and there are six units. The elementary divisor bound tau(M)=O_delta(M^delta), with delta=eta/6, proves the claim. This holds even when the recovered circle has very large radius.

For (1) set L0=D if epsilon=0 and otherwise L0=min(D,(1/(1000 epsilon))^(1/3)); L0>=1. Partition the directions about c into at most ceil(2 pi D/L0) arcs of width <=L0/D. In each arc take orthonormal axes tangential and radial at its starting angle. Radial projection onto the radius-D circle moves each z by <=epsilon. The tangential and radial coordinate spans are at most L0+2epsilon and L0^2/(2D)+2epsilon, by sin t<=t and 1-cos t<=t^2/2. The residual r(z)=|z-c|^2-D^2 has span <=4D epsilon.

For any four such lattice points, the determinant of the three rows (z_j-z_0,r(z_j)-r(z_0)), j=1,2,3, is an integer multiple of sqrt(3)/2. Subtracting the appropriate linear combination of its first two columns replaces its last column with |z_j|^2-|z_0|^2, integral in lattice coordinates; the lattice basis has determinant sqrt(3)/2. Its absolute value is at most

    6(L0+2epsilon)(L0^2/(2D)+2epsilon)(4D epsilon)
    <=24 epsilon L0^3+96 D epsilon^2 L0
    <=0.024+0.0096 < sqrt(3)/2.

For epsilon=0 it vanishes directly. Thus all four-point determinants vanish. If the arc contains three noncollinear points, the affine plane of their lifted points gives a single circle containing all arc points, by solving for the last coordinate and completing the square. Their pairwise distances are <=2(D+epsilon)<=3D, so the norm-shell bound applies. Otherwise the points are collinear or number <=2. The annulus intersects any line in at most two intervals of total length <=4 sqrt(D epsilon): subtract the inner disk chord from the outer, with maximum at tangency to the inner circle. Unit separation bounds the count by 2+4 sqrt(D epsilon)<=2.4, hence at most two. There are O(1+D epsilon^(1/3)) arcs, proving (1).

## 2. Original optimizer terminal consequence

Let A be a one-separated global n-point minimum-diameter configuration of diameter D>=160 without an exact unit equilateral triangle. Pinned theorem W57.ChordCount.exists_connected_core_with_many_diameters (47478956837) gives at least D distinct unordered original diameter chords. Let b count original diameter terminals farther than epsilon from a fixed translated/rotated unit triangular lattice, with 0<=epsilon<=1/(100D). For each 0<eta<1 and sufficiently large D,

    b >= c_eta D^(1-eta)/(1+D epsilon^(1/3)).             (2)

For good-good chords, assign unique nearest lattice labels; this is injective on good terminals by separation. Signed difference vectors of distinct ordered diameter chords are separated by at least one: if w,z are chord vectors and m,p their midpoints, opposite cross distances bound |m-p +/- (w+z)/2| by D, hence |m-p|<=|w-z|/2. Both corresponding endpoint distances are <=|w-z|; if this is less than one, the ordered chords coincide. Thus distinct unordered good-good chords have distinct unsigned lattice-vector labels: two chords with identical labels could be oriented so their vectors differ by <=4epsilon<1. The label norms lie in [D-2epsilon,D+2epsilon], whose squared interval has width 8D epsilon<1. There is at most one integer norm value, yielding O_eta(D^eta) good-good chords.

For each bad terminal x, its good diameter neighbors inject into the shifted annulus of radii D +/- epsilon about x. Bound (1) applies. Bad-bad diameter chords number at most b by the planar diameter-graph bound of Hopf and Pannwitz (or zero if the bad subset has smaller diameter). Thus

    D <= O_eta(D^eta)+b O_eta(D^eta(1+D epsilon^(1/3)))+b.

Absorb the first term for large D. In particular epsilon=0 or epsilon=O(D^-3) forces b=Omega_eta(D^(1-eta)) for every eta>0. For epsilon<=cD^-p, p>=1 and c<=1/100, this gives b=Omega_eta(D^(min(1,p/3)-eta)); p=2 gives exponent 2/3-eta. This is stronger in the ultrathin regime than the previous discrepancy-based estimate.

## 3. Independent common-orientation multigrain corollary

Allow k translates of the same rotated unit triangular lattice with arbitrary shifts; b terminals are farther than epsilon from their union. Assign each good terminal one grain and its nearest label there. For a fixed ordered pair of grains the label differences belong to a single translated lattice. The vector injection above applies within that pair, and label differences are within 2epsilon of the radius-D circle. Assume epsilon<=1/(200D). Bound (1) separately for each grain pair, and for each bad terminal against each grain. Bad-bad chords still number at most b. Therefore

    D <= C_eta D^eta (1+D epsilon^(1/3))(k^2+kb)+b.      (3)

With b=0 and epsilon=O(D^-3), k>=c_eta D^(1/2-eta) for every eta>0, renaming the divisor exponent. For k fixed, b>=c_(eta,k) D^(1-eta) in that regime. Exact membership is included. This strengthens the earlier D^(1/10) grain-count lower bound in the common-orientation special case, not for unrelated orientations.

## 4. Dependencies and scope

Hopf-Pannwitz diameter bound: J. Pach, https://www.renyi.hu/~pach/publications/beginnings020713.pdf, Theorem 2. Eisenstein Euclidean domain, rational-prime factorization and elementary divisor bound are standard number-theoretic inputs (norm a^2-ab+b^2 is equivalent via b -> -b). For the divisor bound, absorb finitely many small-prime suprema of (e+1)/p^(delta e), since for large p each factor is <=1.

The geometric and arithmetic argument is not Lean-verified. A finite computational test can check the lifted determinant and recovered center identities but not the asymptotic bound. No implication from almost-unit triangle density to ultrathin terminal errors is established. The lower bound is compatible with a boundary layer of O(D) exceptions. Neither the positive-density nonunit matching nor the exact universal root is resolved. Seek actual ultrathin terminal coherence with sublinear exceptions, or a nonlocal shortening mechanism.
