# Two regular polygons with distinct centers

**Proposition.** If S is the union of the vertex sets of two complete regular m-gons with distinct centers, has at least 16 points, and has no three collinear points, then its positive distances number at least floor(|S|/2). The radii, orientations, and overlaps are unrestricted. The result covers every m. It leaves arbitrary planar point sets open.

**Reduction of the centers and radii.** Write ζ=exp(2πi/m) and normalize the first polygon to A={ζʲ}. Write the second as B={t+bζʲ}, with t,b nonzero. A point outside all m lines through the origin with directions exp(πij/m) sees m distinct positive distances to A. Indeed, a repeated distance would put it on the bisector of a chord, which is one of those lines, and every seed vertex lies on a line. Since floor(|S|/2)≤m, all vertices of B must lie on those lines in any counterexample. The same statement holds in the other direction.

Consequently (t+bζʲ)ᵐ is real for every j. The discrete Fourier coefficients for k and m−k are conjugate for 1≤k<m. Expanding the power by the binomial theorem and canceling equal binomial coefficients gives

$$t^{m-k}b^k=\overline{t^k b^{m-k}}.$$

At k=1 the absolute values imply |t|=|b|, since m>2. Interchanging the polygons similarly implies |t|=1. Thus both polygons have unit circumradius and each circumcircle contains the other center. With t=eⁱᶿ, b=eⁱᵝ, the same coefficient identity gives m(θ+β)≡0 modulo 2π. Relabeling B allows b=conjugate(t). Normalizing B in turn gives relative center angle θ+π−β and direction −β for A, hence m(θ+π−2β)≡0 modulo 2π. Eliminating β gives t³ᵐ=(−1)ᵐ.

**Even m.** Exactly m/2 of the candidate lines already contain two vertices of A. No new vertex can be placed on them. The origin is forbidden by the same collinearity. Each of the m/2 other lines intersects the circumcircle of B at the origin and at most one other point. At most two vertices may belong to both polygons, since their circles have distinct centers. Thus m≤m/2+2, incompatible with |S|≥16.

**Odd m.** Set h=(m−1)/2, K=Q(ζ), and Tⱼ=ζʲ+ζ⁻ʲ. For j=0,…,h these real numbers are distinct. The old squared chord set is D={2−Tⱼ:1≤j≤h}. The point of B indexed by 2v is ζᵛrᵥ, where rᵥ=tζ⁻ᵛ+conjugate(t)ζᵛ is real. Its squared distances to A form C(rᵥ)={1+rᵥ²−rᵥTⱼ:0≤j≤h}. For rᵥ≠0,1 all h+1 values are positive: rᵥ=−1 would also give positive values since −1 is not an mth root. We have m≥9 in the odd cases of the proposition.

If tᵐ=−1, write t=−ζᵃ. The directions a and a+1 give signed radii q=−2 and p=−T₁. For m≥9 they are both less than −1. Reduce cyclotomic integers modulo a prime above 2. The reduction of ζ retains order m because m is odd. One way to see this is to factor Xᵐ−1 into cyclotomic polynomials and use its separability modulo 2, so roots of Φₘ belong to no proper divisor factor. In particular p is nonzero modulo the prime. The Tⱼ remain distinct for 0≤j≤h, since X+X⁻¹=Y+Y⁻¹ implies X=Y or X=Y⁻¹ in a field. Every member of C(q) is 1 modulo the prime, whereas C(p) can be 1 only when Tⱼ=p modulo the prime, for at most one j. Thus |C(p)∪C(q)|≥2(h+1)−1=m.

In the remaining odd cases tᵐ is a primitive sixth root. Suppose first 3 divides m. Write t as a power of a primitive (6m)th root with exponent coprime to 3. Then t³ lies in Q(ζ₂ₘ)=K, and adjoining t to K gives Q(ζ₆ₘ) since K already contains a cube of the primitive (6m)th root. Euler's totient formula gives [K(t):K]=3. For every v the field K(rᵥ) has degree 3 over K. Indeed tζ⁻ᵛ satisfies X²−rᵥX+1, which precludes rᵥ∈K. Each rᵥ is thus different from 0 and 1, and no value 1+rᵥ²−rᵥTⱼ belongs to K, as that would give rᵥ a quadratic equation over K. Hence D and C(rᵥ) give h+(h+1)=m values.

Finally suppose 3 does not divide m. The two unit circles meet at the two absolute angles θ±π/3. Exactly one of these two directions is an mth root, because m≡1 or 5 modulo 6 and tᵐ is a primitive sixth root. The corresponding vertex of A belongs to B: the parametrization ζᵛrᵥ gives the second intersection of its radial line with the circle through 0 centered at t. Consequently |S|=2m−1. Rotate that shared vertex to 1 using an mth root of unity, preserving A and the relation b=conjugate(t) modulo a relabeling. Now t=e^(±iπ/3). Its quadratic extension over K has automorphism swapping t and its conjugate, as adjoining t gives Q(ζ₃ₘ) of degree two over K. For v=1 the conjugate r′ of r=r₁ differs from r and r+r′=T₁. If 1+r²−rTⱼ belongs to K, subtracting its conjugate gives (r−r′)(r+r′−Tⱼ)=0. Thus at most one j gives a member of K. As r is irrational over K it is nonzero and different from 1, so D and C(r) together give at least 2h=m−1=floor(|S|/2). This exhausts t³ᵐ=−1.

## Unequal orders near each other

**Proposition.** The conjectured global distance bound also holds for the union of two full regular polygons of orders n and m=n+d, where d≥1 and n≥2d+5. Their centers, radii, orientations, and possible common vertices are arbitrary.

If their centers coincide, the angular differences cover all residues modulo L=lcm(m,n). Since n<m<2n, neither order divides the other. Writing n=ag, m=bg for coprime a,b≥2 yields L≥m+n. At least ceil(L/2) different cross distances occur for positive unequal radii, enough for the assertion. If the radii coincide the entire union is on a circle, and any point sees at least floor(|S|/2) distinct positive distances.

Otherwise normalize the larger polygon to the unit mth roots, and write the smaller vertices as t+bωʲ, where ω is a primitive nth root and t,b≠0. Every smaller vertex lies on an axis of the larger polygon in any counterexample. Therefore (t+bωʲ)ᵐ is real for all j. When d<k<n/2, the Fourier slots k and n−k each have a single contributing term from the binomial expansion, since adding n would exceed m. Comparing absolute values gives

$$\frac{|t|}{|b|}=\left(\frac{\binom{m}{n-k}}{\binom{m}{k}}\right)^{1/(n-2k)}=\prod_{i=1}^d\left(\frac{n-k+i}{k+i}\right)^{1/(n-2k)}.$$

Take x=n/2−k and cᵢ=n/2+i. The logarithm of the ith factor is atanh(x/cᵢ)/x, which is strictly increasing in x>0 for x<cᵢ by its positive-power series. The right side therefore decreases strictly with k. Both k=d+1 and k=d+2 qualify by n≥2d+5, and their incompatible values for |t|/|b| prove the proposition.
