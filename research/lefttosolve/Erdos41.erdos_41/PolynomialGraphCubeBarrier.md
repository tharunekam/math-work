# Cubes on affine cubic-polynomial graphs

Let F be a finite field of odd order q, and let f:F^d→F^r have coordinate polynomials of total degree at most three. If d>2r, its additive graph in F^(d+r) contains a cube with three nonzero directions **at every prescribed horizontal center x**. If q≥11 the eight vertices can all be chosen different, still at every center. Thus the exponent 2/3 attained by the anisotropic paraboloid in [SingerCubeAvoidanceThreshold.md](SingerCubeAvoidanceThreshold.md) is optimal within the entire class of affine cubic-polynomial graphs. This is a finite graph theorem, not a density bound for arbitrary integer B₃ sets.

Here a cube means the eight signed sums of three axes about a center (equivalently, the eight subset sums from its lower vertex). Directions in the latter convention are twice the signed axes and are nonzero in odd characteristic. “At center x” prescribes the domain coordinates of the center; its last r coordinates are determined by the graph cube.

## Centered coefficients

Expand f(x+z) as C_x+L_x(z)+Q_x(z)+P(z), with homogeneous parts of degrees zero through three. Q_x depends on x and P is the leading homogeneous cubic part. Let B_x(u,v)=Q_x(u+v)−Q_x(u)−Q_x(v) be the vector-valued symmetric bilinear polar form. Let T(u,v,w) be the coefficient of abc in P(au+bv+cw). It is trilinear, including in characteristic three. No division by 3 or 6 is used.

For ε_i∈{−1,1}, put z=ε₁u+ε₂v+ε₃w. Every function on this sign cube has a unique multilinear expansion because 2 is invertible. The coefficients of ε₁ε₂, ε₁ε₃, ε₂ε₃ in f(x+z) are B_x(u,v), B_x(u,w), B_x(v,w). The coefficient of ε₁ε₂ε₃ is T(u,v,w). Indeed the degree-three part contributes terms of either odd sign parity one or odd sign parity three, and the degree-two part contributes terms of sign parity zero or two. If all four coefficients vanish, the graph values on the sign cube are affine in the three signs and hence form a cube.

## A common isotropic axis at each center

There is a nonzero u with Q_x(u)=0. More precisely, the number Z_x of such nonzero u satisfies

    Z_x ≥ (q−1)(q^d−1)/(q^(2r+1)−1).

Every subspace W of dimension 2r+1 contains a nonzero solution of the r homogeneous quadratic equations. To see this, sum the polynomial product ∏_(i=1)^r(1−Q_(x,i)(z)^(q−1)) over z∈W in F. Its pointwise values are the indicator of simultaneous vanishing. Its degree is less than (2r+1)(q−1), so every monomial has a coordinate exponent below q−1 and sums to zero in F. This includes exponent zero since q=0 in F. The number of solutions is divisible by the characteristic, so cannot equal one, and the origin is a solution. Homogeneity gives at least one whole line of solutions inside W. Double counting incidences of zero lines and (2r+1)-subspaces proves the displayed lower bound: a random W contains a specified line with probability (q^(2r+1)−1)/(q^d−1).

For each such u impose only the 2r homogeneous linear conditions

    B_x(u,w)=0,    T(u,u,w)=0.

Their common kernel has at least q^(d−2r) elements. Select any nonzero w in it. The axes (u,u,w) make all four nonlinear sign coefficients vanish since B_x(u,u)=2Q_x(u)=0. All three graph directions are nonzero. Counting x,u,w gives at least q^d times the lower bound for Z_x times (q^(d−2r)−1) ordered centered cubes with first two axes equal. The parameters can be recovered from an ordered cube using its center and its directed edges.

For q≥11 take any c∈F outside {0,1,−1} and use (u,cu,w). The nonlinear coefficients still vanish by bilinearity and trilinearity. The signed values ±u±cu are four different points. To keep their two translates by ±w disjoint, exclude w in {a u+b c u:a,b∈{0,1,−1}}, a set of at most nine vectors including zero. There remain at least q^(d−2r)−9 choices. Therefore the number of ordered proper cubes is at least

    q^d (q−3) (q−1)(q^d−1)/(q^(2r+1)−1) (q^(d−2r)−9).

For q≥5 and d≥2r+2 one can instead choose w outside the line Fu. The exclusion of at most nine values or one line applies only to the proper-eight-vertex conclusion.

## Sharpness of the domain-to-codomain ratio

For d=2r regard K=F_(q^r) as an r-dimensional F-space and take f:K²→K, (a,b)↦a²−νb² for a nonsquare ν∈K. This is a quadratic polynomial map in F-coordinates. Any graph cube would produce three nonzero projected vectors pairwise orthogonal under the K-bilinear form diag(1,−ν). The form is anisotropic, so two nonzero orthogonal vectors are independent and their common orthogonal complement is zero. This rules out even cubes with repeated directions. The graph has q^(2r) points in an ambient group of q^(3r) elements.

For genuinely quadratic f one does not need the isotropic-axis argument to obtain existence when d>2r. Choose u≠0 arbitrarily, choose any nonzero v in ker B(u,·), and choose any nonzero w in the intersection of the first two kernels. This gives the lower bound q^d(q^d−1)(q^(d−r)−1)(q^(d−2r)−1) oriented cubes. At d=2r, a quadratic graph is cube-free exactly when for every nonzero u the map B(u,·) has rank r and the kernels for every nonzero orthogonal pair u,v intersect trivially. A rank-deficient B(u,·) has a kernel of dimension >r; pick any nonzero v in it, and the joint kernel is necessarily nonzero. Conversely the two stated conditions preclude a third direction.

The companion validator checks 1,067,872 complete eight-value graph arrays at forty centers in seven cubic maps, including characteristic three and maps with two output coordinates. It compares direct affine-cube identities against both lower bounds without using the sign-polynomial expansion. The general proof in this note is mathematical; it has not been kernel-verified.
