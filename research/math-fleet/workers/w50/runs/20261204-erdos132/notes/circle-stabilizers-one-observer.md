# Distances from a circle and one additional point

Let h≥1 and let B consist of h distinct points on a circle of positive radius. Let p be a point whose distance from the center is positive and differs from the circle radius. Write D for the number of distinct positive distances in B together with p. If m=2h−2D−1 is positive, then

    m(m+21) ≤ 44h.

In particular, for all h≥1 the configuration determines at least h+19/4−sqrt(441+176h)/4 distinct distances whenever m>0. If m≤0, integrality already yields D≥h. The result gives h−sqrt(11h)+O(1) with explicit constants. For any larger n-point set containing this configuration and R rare distance values, the same inequality applies with m replaced by any positive integer at most 2h−2D−1. For example use the total spectrum bound D≤floor(n/2)+R. For a set of at least five points with at most one rare value, the frequency budget gives D≤floor(n/2). Therefore a necessary condition when e=2h−n−1>0 is e(e+21)≤44h. This gives an explicit obstruction when the circle contains more than half the sites by an additive term of order sqrt(n).

## The quotient set and its stabilizer

Normalize the circle to unit radius centered at the origin, and identify the plane with the complex numbers. Let U denote the h normalized circle points and Q=U/U. Its normalized positive chord lengths are the square roots of 2−q−1/q for q∈Q different from 1. Each chord corresponds to at most two ratios. Thus |Q|≤2D+1; translation of U by the inverse of any one member also gives |Q|≥h. Define d=2h−|Q|. Then m≤d≤h.

Let H={w in the circle: wQ=Q}. It is a finite subgroup, since w↦wq is an injection H→Q for each q∈Q. All its members are roots of unity. Write g=|H|, let k count the H-cosets meeting U, and let q count the H-cosets in Q. Kneser’s addition theorem applied to U and its inverse gives |Q|≥2kg−g. Consequently g≥2h−|Q|=d. Also

    kd≤kg≤(|Q|+g)/2,    k≤(|Q|/d+1)/2=h/d,
    q=|Q|/g≤(2h−d)/d.

The normalized Kneser inequality k≤(|Q|/g+1)/2 and g≥d give k≤(|Q|/d+1)/2=h/d.

Kneser’s theorem in this form appears in Matt DeVos, “A short proof of Kneser’s addition theorem for abelian groups.” Its use for internal circle distances was previously studied by Koji Momihara and Masashi Shinohara in “Distance sets on circles.” The observer and the torsion-curve count provide the additional constraints here.

https://arxiv.org/abs/1303.3539
https://imsarchives.nus.edu.sg/oldwww/Programs/016combin/files/koji.pdf

## Counting the old spokes

Call a measured spoke old when its length was already realized inside B. Let E be the number of sites carrying old spokes. Fix a coset αH meeting U and a coset βH in Q. An old-spoke incidence with site αX and quotient βY yields the Laurent polynomial equation

    |p|²−1 − conjugate(p) α X − p α⁻¹ X⁻¹ + β Y + β⁻¹ Y⁻¹ = 0,    X,Y ∈ H.

All five coefficients are nonzero. The Newton polygon has area two. The polynomial has no factor defining a translated one-dimensional subtorus. Indeed, its restriction to X=A T^u, Y=B T^v cannot vanish identically for integers u,v not both zero. If both exponents are nonzero, its constant term remains |p|²−1. If either exponent is zero, the two powers of the other variable have distinct exponents and nonzero coefficients. This also excludes any binomial factor with nonprimitive exponent pair by passing to a component.

By the Beukers–Smyth theorem for Laurent polynomials with complex coefficients, each coset pair contributes at most 44 torsion points. Sum over the kq ordered coset pairs. Every old spoke of nondiametral positive length contributes two distinct quotient choices in Q; they are inverse to each other. The only possible self-inverse positive chord corresponds to −1. At most two such spokes occur, since p differs from the center and two distinct circles have at most two common points. Therefore 2E−2≤44kq, or E≤22kq+1. This argument places the arbitrary phases α and β in the coefficients and makes no torsion assumption on p or the phases.

Frits Beukers and Chris Smyth, “Cyclotomic points on curves,” §4.1, give the 22-times-area bound and the binomial exceptional components.

https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf

## Combining both counts

Each new spoke length occurs at most twice. At least (|Q|−1)/2 distinct positive lengths already occur inside B. Hence

    E ≥ h−2D+|Q|−1 = h+m−d.

It follows that

    d²(h+m−1−d) ≤ d²(E−1) ≤ 22(dk)(dq) ≤ 22h(2h−d).

Since d is between m and h, the product (d−m+1)(h−d) is nonnegative. Expanding gives d(h+m−1−d)≥h(m−1). Multiplication by d≥m yields

    h m(m−1) ≤ 22h(2h−m).

Cancel h and collect terms to obtain m(m+21)≤44h.

An argument already recorded in the finite-rank W50 notes supplies a much larger absolute constant bound on h−D using a unit-equation theorem whenever |Q|≤2h. The present estimate has a short proof, a numerical constant and no unit-equation constant. No optimality claim is made for the square-root correction.

## Rare distances for one observer

Let A consist of B and p, let n=h+1, and let F count the positive lengths whose multiplicity in A exceeds n. An internal chord graph on B has maximum degree two, and each positive length can account for at most two spokes through p. Thus a frequent length has exactly h internal edges and two spokes. Its internal graph has degree two at every vertex. The two angular ratios u and u⁻¹ that give the length are distinct, and multiplication by either preserves B. Indeed, any vertex has both the forward and backward partner in B. A ratio −1 has at most one partner per vertex.

Take H₀={v:vB=B}. Write g=|H₀| and k=h/g. Distinct frequent lengths use disjoint inverse pairs in H₀, so 2F≤g−1. Each of the two observer spokes for one such length gives one site and two distinct ratio choices in H₀. Over each of the k occupied site cosets of H₀ and the single ratio coset H₀, the same Laurent equation has at most 44 torsion solutions. The (site,ratio) records from different lengths are disjoint. Therefore 4F≤44k, and

    F(2F+1) ≤ Fg ≤ 11h.

Every realized length is either frequent or rare in the canonical sense. Consequently R=D−F and

    R ≥ h+5−(sqrt(441+176h)+sqrt(1+88h))/4.

The bound holds for h≥1 even when m≤0 because then D≥h. For every h≥3 the leading coefficient one is attained by an explicit family with R=h. Take the regular h-gon of radius one and an observer at radius four on a symmetry axis. For odd h choose an axis through a vertex; the reflection fixes one vertex and interchanges the others in pairs. For even h choose the axis through opposite edge midpoints; it interchanges all vertices in pairs. Equality of two spokes is equivalent to reflection of their endpoints across the chosen axis. There are ceil(h/2) distinct spokes and floor(h/2) distinct internal chords. Each spoke has length at least three, while each internal chord has length at most two. Every internal multiplicity is at most h and every spoke multiplicity is at most two. Therefore all h positive values are rare.

### The order of the frequent-length estimate

The square-root order for F itself is attained by a separate construction. For an odd integer g≥3, use the rotations H of order g about the unit circle and put p on the positive real axis at radius t=1+sin(π/g). For each j=1,…,(g−1)/2 let ℓ_j=2sin(πj/g). Since t−1<ℓ_j<t+1, the unit circle and the circle of radius ℓ_j about p meet in two distinct sites. Include the full H-orbit of each of these two sites in B. This produces g≤h≤g(g−1). Each ℓ_j has exactly h internal edges: from each site its two partners at angles ±2πj/g belong to B, and each undirected edge is counted twice. Both designated observer edges have length ℓ_j. Each of the (g−1)/2 values is frequent in the resulting (h+1)-point set. Hence F≥(g−1)/2≥(√h−1)/2 on an unbounded sequence of sizes. The initial axial regular-polygon construction supplies the sharp leading coefficient for R. The orbit construction here supplies the sharp exponent for F.
